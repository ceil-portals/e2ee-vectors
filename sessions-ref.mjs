// Copyright (c) 2026 ceil.dev
// SPDX-License-Identifier: MIT

// Reference for the sessions of the relay encryption, built on the messages of
// e2ee-ref.mjs, and the scenarios that check an implementation of them. The current time and the ephemeral keys are
// parameters: there is no timer and no random value. Node 22, built-in `crypto` only.
// Run: node sessions-ref.mjs > sessions.json
// Check: node sessions-ref.mjs | cmp - sessions.json
// It is written for producing and checking test cases, not for use in an app.
//
// sessions.json holds one scenario for each of the required tests 9 to 22; `test` is the number.
// - `sides`: each side starts with no session. It uses the keys of `ephemeralPrivate` in order, one for each new
//   initiation and each new response. `limits.dataMessages` replaces the number of data messages that a session sends,
//   2^32. No scenario replaces another limit. Payloads also arrive from sides that are not listed.
// - `steps`: `input` is one input to one side at the time `at`, in milliseconds, and `outputs` is everything that the side
//   returns for it, in order. The input `send` is a frame for a far side, and `arrive` is a payload from an address. The
//   output `payload` is a payload to send to an address, `frame` is a frame for the core and the far side it came from,
//   and `state` is a request that the core sends its state for a far side. The time grows from step to step, except in
//   the last steps of scenario 20, where the clock of a side was set back.
// Bytes are hex, and a key is its 32 bytes. Each input is complete, so a side can receive its inputs without waiting for
// the outputs of earlier ones.
import crypto from "node:crypto";
import fs from "node:fs";
import {
  attempt, canonical, craftInitiation, createMemory, DATA, dataMessage, dh, finish, hex, INITIATION, initiate, NO_SESSION,
  PROLOGUE, publicOf, receive, respond, RESPONSE, typeOf, unhex,
} from "./e2ee-ref.mjs";

// ── the sessions of one side ─────────────────────────────────────────────────

// The limits of the sessions, except the number of data messages that a session sends. Times are in milliseconds.
const FAR_SIDES = 256;
const FAR_SIDES_PER_ADDRESS = 4;
const UNCONFIRMED = 64;
const UNCONFIRMED_AGE = 30_000;
const STARTED_AGE = 30_000;
const INITIATION_INTERVAL = 1_000;
const NO_SESSION_INTERVAL = 1_000;
const NO_SESSION_ADDRESSES = 64;
const SILENCE = 5_000;
const RENEWAL_AGE = 3_600_000;
const SESSION_AGE = 7_200_000;

/** The largest frame in bytes. */
const LARGEST_FRAME = 65_510;

/**
 * The sessions of one side. `ephemeral` returns the private key of a new ephemeral key pair. `dataMessages` is the
 * number of data messages that a session sends: a parameter, because no test can send 2^32 of them. `send` and `arrive`
 * receive the time of the input in milliseconds and return its outputs, in order:
 * - `{ kind: "payload", address, payload }`: a payload to send to an address;
 * - `{ kind: "frame", address, key, frame }`: a frame for the core, and the far side it came from;
 * - `{ kind: "state", address, key }`: a request that the core sends its state for a far side.
 */
export const createSessions = ({ staticPrivate, ephemeral, dataMessages = 2 ** 32 }) => {
  const own = publicOf(staticPrivate);
  // The time of the last input, and the time that passed from one input to the next, added up.
  let last = 0;
  let passed = 0;
  // The far sides, in the order of their last use. Each holds its `address` and `key`; the session `current`;
  // `previous`, the sessions that current replaced, the newest first; the initiation `started`; `initiatedAt`, the time
  // an initiation was last sent to it; `sentAt`, the time a data message was last sent to it; and `silentSince`, the start
  // of the count of rule 6, or undefined when no count is running.
  const farSides = new Map();
  // The unconfirmed sessions by the sender's address, in the order in which they were made.
  const unconfirmed = new Map();
  // The time of the last `04`, by the address it was sent to.
  const noSessionSent = new Map();

  const idOf = (address, key) => `${address}.${hex(key)}`;
  const farSideOf = (address, key) => farSides.get(idOf(address, key)) ?? { address, key, previous: [] };
  const heldAt = (address) => [...farSides.values()].filter((side) => side.address === address);
  const newSession = (sendKey, receiveKey, at) => ({ sendKey, receiveKey, memory: createMemory(), sent: 0, at, doubted: false });

  /** Begins an input and returns the time at which it is handled: the time that passed from one input to the next, added
   * up. An input with an earlier time than the input before it adds nothing, so a clock that is set back delays nothing.
   * Forgets everything that is past its time (rules 1, 7 and 8). */
  const begin = (time) => {
    const now = (passed += Math.max(0, time - last));
    last = time;
    for (const [id, side] of farSides) {
      if (side.current !== undefined && now - side.current.at > SESSION_AGE) side.current = undefined;
      side.previous = side.previous.filter((session) => now - session.at <= SESSION_AGE);
      if (side.started !== undefined && now - side.started.at >= STARTED_AGE) side.started = undefined;
      if (side.current === undefined && side.previous.length === 0 && side.started === undefined) farSides.delete(id);
    }
    for (const [address, { session }] of unconfirmed) if (now - session.at >= UNCONFIRMED_AGE) unconfirmed.delete(address);
    for (const [address, at] of noSessionSent) if (now - at >= NO_SESSION_INTERVAL) noSessionSent.delete(address);
    return now;
  };

  /** Marks a far side as used. One that is not held yet replaces the one used longest ago where a limit is reached
   * (rule 8): at its address, or in the whole table. */
  const use = (side) => {
    const id = idOf(side.address, side.key);
    if (!farSides.delete(id)) {
      const sameAddress = heldAt(side.address);
      if (sameAddress.length >= FAR_SIDES_PER_ADDRESS) farSides.delete(idOf(side.address, sameAddress[0].key));
      else if (farSides.size >= FAR_SIDES) farSides.delete(farSides.keys().next().value);
    }
    farSides.set(id, side);
  };

  /** Makes a confirmed session the current one. The two that current replaced last are held; with no old current, the
   * previous sessions stay as they are (rules 3 and 4). */
  const confirm = (side, session) => {
    if (side.current !== undefined) side.previous = [side.current, ...side.previous].slice(0, 2);
    side.current = session;
    side.silentSince = undefined;
  };

  /** The next data message of the current session. The count of rule 6 starts at it when no count is running, or when the
   * data message before it was sent 5 seconds ago or more. */
  const encrypted = (side, frame, now) => {
    if (side.silentSince === undefined || now - side.sentAt >= SILENCE) side.silentSince = now;
    side.sentAt = now;
    return { kind: "payload", address: side.address, payload: dataMessage(side.current.sendKey, side.current.sent++, frame) };
  };

  /** A frame for the core. A frame of zero bytes is not passed to it. */
  const decrypted = ({ address, key }, frame) => (frame.length === 0 ? [] : [{ kind: "frame", address, key, frame }]);

  /** Rule 1: the core sends a frame to a far side. */
  const send = (address, key, frame, time) => {
    const now = begin(time);
    if (!canonical(key) || key.equals(own) || frame.length > LARGEST_FRAME) return [];
    const side = farSideOf(address, key);
    const outputs = [];
    const usable = side.current !== undefined && side.current.sent < dataMessages;
    if (usable) {
      outputs.push(encrypted(side, frame, now));
      if (now - side.silentSince >= SILENCE) side.current.doubted = true; // rule 6
    }
    const renew = !usable || side.current.doubted || now - side.current.at > RENEWAL_AGE;
    if (renew && (side.initiatedAt === undefined || now - side.initiatedAt >= INITIATION_INTERVAL)) {
      if (side.started === undefined) {
        const ephemeralPrivate = ephemeral();
        const { value } = attempt(() => initiate({ prologue: PROLOGUE, staticPrivate, ephemeralPrivate, responderStatic: key }));
        // A key with which every DH result is zero: no initiation to it can be written.
        if (value === undefined) return [];
        side.started = { ...value, ephemeralPrivate, at: now };
      }
      side.initiatedAt = now;
      outputs.push({ kind: "payload", address, payload: side.started.message });
    }
    use(side);
    return outputs;
  };

  /** Rule 2: an initiation arrives. */
  const initiationArrived = (address, initiation, now) => {
    const held = unconfirmed.get(address);
    if (held?.initiation.equals(initiation)) return [{ kind: "payload", address, payload: held.response }];
    const { value } = attempt(() => respond({ prologue: PROLOGUE, staticPrivate, ephemeral, initiation }));
    if (value === undefined) return [];
    unconfirmed.delete(address);
    if (unconfirmed.size >= UNCONFIRMED) unconfirmed.delete(unconfirmed.keys().next().value);
    const session = newSession(value.toInitiator, value.toResponder, now);
    unconfirmed.set(address, { key: value.initiatorStatic, initiation, response: value.message, session });
    return [{ kind: "payload", address, payload: value.message }];
  };

  /** Rule 3: a response arrives. */
  const responseArrived = (address, response, now) => {
    for (const side of heldAt(address)) {
      if (side.started === undefined) continue;
      const { value } = attempt(() => finish({ ...side.started, staticPrivate, response }));
      if (value === undefined) continue;
      side.started = undefined;
      confirm(side, newSession(value.toResponder, value.toInitiator, now));
      return [encrypted(side, Buffer.alloc(0), now), { kind: "state", address, key: side.key }];
    }
    return [];
  };

  /** Rule 4: a data message arrives. */
  const dataArrived = (address, message, now) => {
    for (const side of heldAt(address)) {
      for (const session of [side.current, ...side.previous]) {
        if (session === undefined) continue;
        const { result, frame } = receive(session.receiveKey, session.memory, message);
        if (result === "not opened") continue;
        if (result === "dropped") return [];
        side.silentSince = undefined;
        use(side);
        return decrypted(side, frame);
      }
    }
    const held = unconfirmed.get(address);
    // The memory of an unconfirmed session is empty, so it drops nothing.
    const { result, frame } = held === undefined ? {} : receive(held.session.receiveKey, held.session.memory, message);
    if (result === "accepted") {
      unconfirmed.delete(address);
      const side = farSideOf(address, held.key);
      confirm(side, held.session);
      use(side);
      return [...decrypted(side, frame), { kind: "state", address, key: side.key }];
    }
    if (noSessionSent.has(address) || noSessionSent.size >= NO_SESSION_ADDRESSES) return [];
    noSessionSent.set(address, now);
    return [{ kind: "payload", address, payload: Buffer.from([NO_SESSION]) }];
  };

  /** Rule 5: `04` arrives. */
  const noSessionArrived = (address) => {
    for (const side of heldAt(address)) if (side.current !== undefined) side.current.doubted = true;
    return [];
  };

  const arrive = (address, payload, time) => {
    const now = begin(time);
    const type = typeOf(payload);
    if (type === INITIATION) return initiationArrived(address, payload, now);
    if (type === RESPONSE) return responseArrived(address, payload, now);
    if (type === DATA) return dataArrived(address, payload, now);
    if (type === NO_SESSION) return noSessionArrived(address);
    return [];
  };

  return { send, arrive };
};

// ── the scenarios ────────────────────────────────────────────────────────────

const sha256 = (text) => crypto.createHash("sha256").update(text).digest();
const addressOf = (name) => hex(sha256(`address of ${name}`)).slice(0, 32);

/** Alice and bob are the initiator and the responder of vectors.json, so their first handshake has the bytes of that
 * file. The keys and the address of every other side come from its name. */
const KNOWN = {
  alice: {
    address: "97bfbf34ad63b6ccb898a9b3ea5803d5",
    staticPrivate: unhex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"),
    firstEphemeral: unhex("202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"),
  },
  bob: {
    address: "e31a938f1a201741f7bd3673148e55a5",
    staticPrivate: unhex("404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"),
    firstEphemeral: unhex("606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f"),
  },
};

/** Plays a scenario and records it. The expected outputs of every step are written in the scenario, in a short notation: `01#2` and `02#2`
 * are the second initiation and the second response of the scenario (a repeated one keeps its number), `03:5` is a data
 * message with the counter 5, `04` is itself, `frame alice hello` is the frame `hello` with alice as the far side, and
 * `state alice` requests the state for alice. */
const record = ({ test, name, play }) => {
  const sides = {};
  const steps = [];
  const names = new Map();
  const handshakes = { [INITIATION]: [], [RESPONSE]: [] };
  let latest = 0;

  const inWords = ({ kind, address, key, frame, payload }) => {
    if (kind === "state") return `state ${names.get(`${address}.${hex(key)}`)}`;
    if (kind === "frame") return `frame ${names.get(`${address}.${hex(key)}`)} ${frame}`;
    if (payload[0] === DATA) return `03:${payload.readBigUInt64BE(1)}`;
    if (payload[0] === NO_SESSION) return "04";
    const known = handshakes[payload[0]];
    if (!known.includes(hex(payload))) known.push(hex(payload));
    return `0${payload[0]}#${known.indexOf(hex(payload)) + 1}`;
  };
  const recorded = (one) => Object.fromEntries(Object.entries(one).map(([key, value]) => [key, Buffer.isBuffer(value) ? hex(value) : value]));

  /** A side whose steps are recorded, or only played when `played` is true. `send` and `arrive` return the payloads
   * among the outputs. */
  const side = (name, { as = name, address = KNOWN[as]?.address ?? addressOf(as), dataMessages, played = false } = {}) => {
    const staticPrivate = KNOWN[as]?.staticPrivate ?? sha256(`static key of ${as}`);
    const key = publicOf(staticPrivate);
    const used = [];
    const ephemeral = () => {
      const first = used.length === 0 ? KNOWN[name]?.firstEphemeral : undefined;
      used.push(first ?? sha256(`ephemeral key ${used.length + 1} of ${name}`));
      return used.at(-1);
    };
    const sessions = createSessions({ staticPrivate, ephemeral, dataMessages });
    if (!names.has(`${address}.${hex(key)}`)) names.set(`${address}.${hex(key)}`, name);

    const step = (at, input, outputs, expected, note, clockSetBack) => {
      const where = `scenario ${test}, step ${steps.length + 1} (${name}, ${at} ms)`;
      // The time goes back only at a step that is marked for it.
      if (at < latest !== clockSetBack) throw new Error(`${where}: the latest time is ${latest}`);
      latest = Math.max(latest, at);
      const got = outputs.map(inWords);
      if (JSON.stringify(got) !== JSON.stringify(expected)) throw new Error(`${where}: [${got.join(", ")}] and not [${expected?.join(", ")}]`);
      if (outputs.some((output) => output.address !== input.address)) throw new Error(`${where}: an output for another address`);
      sides[name] ??= { address, staticPrivate: hex(staticPrivate), staticPublic: hex(key), limits: dataMessages && { dataMessages }, ephemeralPrivate: used };
      steps.push({ at, side: name, note, input: recorded(input), outputs: outputs.map(recorded) });
    };
    const run = (at, input, outputs, expected, note, { clockSetBack = false } = {}) => {
      if (!played) step(at, input, outputs, expected, note, clockSetBack);
      return outputs.filter((output) => output.kind === "payload").map((output) => output.payload);
    };
    return {
      name, address, key, staticPrivate,
      send: (at, to, frame, expected, note, options) => {
        const input = { kind: "send", address: to.address, key: to.key, frame: Buffer.from(frame) };
        return run(at, input, sessions.send(input.address, input.key, input.frame, at), expected, note, options);
      },
      arrive: (at, from, payload, expected, note, options) => {
        const input = { kind: "arrive", address: from.address, payload };
        return run(at, input, sessions.arrive(input.address, payload, at), expected, note, options);
      },
    };
  };

  play(side);
  for (const one of Object.values(sides)) one.ephemeralPrivate = one.ephemeralPrivate.map(hex);
  return { test, name, sides, steps };
};

const scenarios = [];
const scenario = (test, name, play) => void scenarios.push({ test, name, play });

/** `one` enters `two`, and both have one confirmed session. The handshake is number `n` of its scenario. */
const meet = (one, two, at = 0, n = 1) => {
  const [initiation] = one.send(at, two, "first", [`01#${n}`], "no session: the frame is dropped and an initiation is sent");
  const [response] = two.arrive(at + 20, one, initiation, [`02#${n}`]);
  const [empty] = one.arrive(at + 40, two, response, ["03:0", `state ${two.name}`]);
  two.arrive(at + 60, one, empty, [`state ${one.name}`], "the data message confirms the session");
  return { initiation, response };
};

/** Both sides start at the same time, as the first steps of a scenario. Afterwards each sends under the session that the
 * other side started, and holds the session that it started as a previous one. */
const cross = (one, two) => {
  const [fromOne] = one.send(0, two, "first", ["01#1"]);
  const [fromTwo] = two.send(1, one, "first", ["01#2"]);
  const [toOne] = two.arrive(20, one, fromOne, ["02#1"]);
  const [toTwo] = one.arrive(21, two, fromTwo, ["02#2"]);
  const [emptyOfOne] = one.arrive(40, two, toOne, ["03:0", `state ${two.name}`], `the session that ${one.name} started becomes current`);
  const [emptyOfTwo] = two.arrive(41, one, toTwo, ["03:0", `state ${one.name}`], `the session that ${two.name} started becomes current`);
  two.arrive(60, one, emptyOfOne, [`state ${one.name}`], `the session that ${one.name} started becomes current, and the other one previous`);
  one.arrive(61, two, emptyOfTwo, [`state ${two.name}`], `the session that ${two.name} started becomes current, and the other one previous`);
};

const changed = (message) => Buffer.concat([message.subarray(0, -1), Buffer.from([message.at(-1) ^ 1])]);
const topBitSet = (key) => Buffer.concat([key.subarray(0, 31), Buffer.from([key[31] | 0x80])]);
const noSession = Buffer.from([NO_SESSION]);

scenario(9, "a frame with no session", (side) => {
  const alice = side("alice"), bob = side("bob");
  const [initiation] = alice.send(0, bob, "one", ["01#1"], "no session: the frame is dropped and an initiation is sent");
  const [response] = bob.arrive(20, alice, initiation, ["02#1"], "the session is unconfirmed: no request for the state");
  const [empty] = alice.arrive(40, bob, response, ["03:0", "state bob"], "the session is confirmed: one data message with an empty frame, then the request for the state");
  bob.arrive(60, alice, empty, ["state alice"], "the data message confirms the session; its empty frame is not passed to the core");
  const [one] = alice.send(60, bob, "one", ["03:1"], "the core sends the frame again");
  const [two] = bob.send(60, alice, "two", ["03:0"]);
  bob.arrive(80, alice, one, ["frame alice one"], "a frame, and no second request for the state");
  alice.arrive(80, bob, two, ["frame bob two"]);
  const [three] = alice.send(100, bob, "three", ["03:2"]);
  const [four] = bob.send(100, alice, "four", ["03:1"]);
  bob.arrive(120, alice, three, ["frame alice three"]);
  alice.arrive(120, bob, four, ["frame bob four"]);
});

scenario(10, "a forged initiation", (side) => {
  // The attacker holds bob's private key, knows alice's public key, and sends from alice's address.
  const alice = side("alice"), bob = side("bob");
  const ephemeralPrivate = sha256("ephemeral key of the attacker");
  const { message: forged, state } = craftInitiation({
    prologue: PROLOGUE,
    responderStatic: bob.key,
    ephemeralPublic: publicOf(ephemeralPrivate),
    es: dh(ephemeralPrivate, bob.key),
    staticWritten: alice.key,
    ss: dh(bob.staticPrivate, alice.key),
  });
  const [response] = bob.arrive(0, alice, forged, ["02#1"], "the forged initiation names alice's key and opens: an unconfirmed session");
  // The attacker computes `ee`. For `se` it needs alice's private key or bob's ephemeral one, so it uses another result.
  const ephemeralOfBob = response.subarray(1, 33);
  state.mixKey(dh(ephemeralPrivate, ephemeralOfBob));
  state.mixKey(dh(bob.staticPrivate, ephemeralOfBob));
  const [guess] = state.split();
  bob.arrive(20, alice, dataMessage(guess, 0, Buffer.from("forged")), ["04"], "the data message of the attacker does not open: no frame and no request for the state");
  const [initiation] = bob.send(40, alice, "one", ["01#1"], "there is no far side: nothing is sent under the unconfirmed session");
  const [nextResponse] = alice.arrive(60, bob, initiation, ["02#2"]);
  const [empty] = bob.arrive(80, alice, nextResponse, ["03:0", "state alice"], "the first confirmed session with alice");
  alice.arrive(100, bob, empty, ["state bob"]);
});

scenario(11, "the same initiation twice", (side) => {
  const alice = side("alice"), bob = side("bob");
  const [initiation] = alice.send(0, bob, "one", ["01#1"]);
  const [response] = bob.arrive(20, alice, initiation, ["02#1"]);
  bob.arrive(30, alice, initiation, ["02#1"], "the same initiation bytes: the same response bytes");
  // Refused initiations from alice's address. Each is correct except for the one part that is named.
  const ephemeralPrivate = sha256("ephemeral key of a refused initiation");
  const refused = (change) =>
    craftInitiation({
      prologue: PROLOGUE,
      responderStatic: bob.key,
      ephemeralPublic: publicOf(ephemeralPrivate),
      es: dh(ephemeralPrivate, bob.key),
      staticWritten: alice.key,
      ss: dh(alice.staticPrivate, bob.key),
      ...change,
    }).message;
  bob.arrive(31, alice, changed(initiation), [], "an initiation with a changed byte: nothing changes");
  bob.arrive(32, alice, refused({ staticWritten: topBitSet(alice.key) }), [], "the static key is not canonical: nothing changes");
  bob.arrive(33, alice, refused({ staticWritten: bob.key, ss: dh(bob.staticPrivate, bob.key) }), [], "the static key is the own key of this side: nothing changes");
  bob.arrive(34, alice, refused({ ephemeralPublic: Buffer.alloc(32), es: Buffer.alloc(32) }), [], "a DH result is zero: nothing changes");
  const ofOrder8 = unhex("e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800");
  bob.arrive(35, alice, refused({ staticWritten: ofOrder8, ss: Buffer.alloc(32) }), [], "the static key has order 8, so the DH result ss is zero: nothing changes, and no ephemeral key is requested");
  const elsewhere = { address: addressOf("somebody else") };
  bob.arrive(40, elsewhere, initiation, ["02#2"], "the same bytes from another address: another response, with the second ephemeral key");
  bob.arrive(50, alice, initiation, ["02#1"], "the first response again: each address has a separate unconfirmed session");
  alice.arrive(60, bob, changed(response), [], "a response with a changed byte: the started initiation stays as it was");
  alice.arrive(65, elsewhere, response, [], "the response from another address: no initiation was started there");
  const [empty] = alice.arrive(70, bob, response, ["03:0", "state bob"]);
  alice.arrive(80, bob, response, [], "the response again: there is no started initiation");
  bob.arrive(85, elsewhere, empty, ["04"], "the data message from another address: the unconfirmed session there has other keys");
  bob.arrive(90, alice, empty, ["state alice"]);
  const [one] = alice.send(100, bob, "one", ["03:1"]);
  bob.arrive(120, alice, one, ["frame alice one"]);
});

scenario(12, "a replayed initiation", (side) => {
  const alice = side("alice"), bob = side("bob");
  const { initiation } = meet(alice, bob);
  const [one] = alice.send(100, bob, "one", ["03:1"]);
  bob.arrive(120, alice, one, ["frame alice one"]);
  const [replayed] = bob.arrive(2000, alice, initiation, ["02#2"], "the replayed initiation opens: an unconfirmed session, and the current one stays");
  alice.arrive(2020, bob, replayed, [], "there is no started initiation");
  const [two] = alice.send(2100, bob, "two", ["03:2"]);
  bob.arrive(2120, alice, two, ["frame alice two"], "the frame opens under the current session: no 04");
  const [three] = bob.send(2200, alice, "three", ["03:0"], "bob sends under the current session too");
  alice.arrive(2220, bob, three, ["frame bob three"]);
});

scenario(13, "both sides start at the same time", (side) => {
  const alice = side("alice"), bob = side("bob");
  cross(alice, bob);
  for (let n = 1; n <= 30; n++) {
    const [a] = alice.send(n * 1000, bob, `a${n}`, [`03:${n - 1}`], n === 6 ? "every frame of bob opened under previous, so there is no silence and no initiation" : undefined);
    bob.arrive(n * 1000 + 20, alice, a, [`frame alice a${n}`], n === 1 ? "opens under previous" : undefined);
    const [b] = bob.send(n * 1000 + 500, alice, `b${n}`, [`03:${n - 1}`]);
    alice.arrive(n * 1000 + 520, bob, b, [`frame bob b${n}`], n === 1 ? "opens under previous" : undefined);
  }

  // Alice completes another handshake while data messages of both sides are in transit. Each side holds the session that
  // the other side sent them under as the older of its two previous sessions.
  alice.arrive(31_000, bob, noSession, [], "a forged 04: alice's next frame starts a handshake");
  const [a31, initiation] = alice.send(31_100, bob, "a31", ["03:30", "01#3"], "the relay delays the data message");
  const [a32] = alice.send(31_105, bob, "a32", ["03:31"], "the relay delays this data message");
  const [b31] = bob.send(31_110, alice, "b31", ["03:30"], "the relay delays this data message");
  const [response] = bob.arrive(31_120, alice, initiation, ["02#3"]);
  const [b32] = bob.send(31_125, alice, "b32", ["03:31"]);
  const [empty] = alice.arrive(31_140, bob, response, ["03:0", "state bob"], "a third session becomes current at alice");
  const [a33] = alice.send(31_145, bob, "a33", ["03:1"]);
  alice.arrive(31_150, bob, b31, ["frame bob b31"], "opens under the older previous session: no 04");
  bob.arrive(31_160, alice, empty, ["state alice"], "the third session becomes current at bob");
  alice.arrive(31_165, bob, b32, ["frame bob b32"], "opens under the older previous session");
  bob.arrive(31_170, alice, a31, ["frame alice a31"], "opens under the older previous session: no 04");
  bob.arrive(31_171, alice, a32, ["frame alice a32"], "opens under the older previous session");
  bob.arrive(31_175, alice, a33, ["frame alice a33"], "opens under current");
  const [b33] = bob.send(31_200, alice, "b33", ["03:0"], "the relay delays this data message");
  alice.send(33_000, bob, "a34", ["03:2"]);
  alice.send(36_140, bob, "a35", ["03:3"], "5 seconds after the empty data message: the count of the silence ended with the frames under the older previous session");
  alice.arrive(36_200, bob, b33, ["frame bob b33"], "opens under current");
});

scenario(14, "an unconfirmed session becomes current", (side) => {
  const alice = side("alice"), bob = side("bob");
  meet(alice, bob);
  const [late] = alice.send(100, bob, "late one", ["03:1"], "the relay delays this data message");
  const [later] = alice.send(110, bob, "late two", ["03:2"], "the relay delays this data message");
  const [latest] = alice.send(120, bob, "late three", ["03:3"], "the relay delays this data message");
  bob.arrive(1100, alice, noSession, []);
  const [, ofBob] = bob.send(1110, alice, "one", ["03:0", "01#2"], "bob starts a handshake; the relay delays its initiation");
  alice.arrive(1120, bob, noSession, []);
  const [, initiation] = alice.send(1130, bob, "two", ["03:4", "01#3"]);
  const [response] = bob.arrive(1150, alice, initiation, ["02#2"]);
  const [empty] = alice.arrive(1170, bob, response, ["03:0", "state bob"]);
  bob.arrive(1190, alice, empty, ["state alice"], "the unconfirmed session becomes current, and the first session previous");
  const [three] = alice.send(1200, bob, "three", ["03:1"]);
  const [four] = alice.send(1210, bob, "four", ["03:2"]);
  bob.arrive(1220, alice, three, ["frame alice three"], "opens under current: no second request for the state");
  bob.arrive(1230, alice, four, ["frame alice four"]);
  bob.arrive(1240, alice, late, ["frame alice late one"], "opens under previous");
  bob.arrive(1250, alice, late, [], "the same data message again: dropped by the memory of the previous session");

  // The initiation that bob started is still held after the other session was confirmed.
  const [nextResponse] = alice.arrive(1300, bob, ofBob, ["02#3"]);
  const [emptyOfBob] = bob.arrive(1320, alice, nextResponse, ["03:0", "state alice"], "a third session becomes current; the second and the first are the two previous ones");
  bob.arrive(1330, alice, later, ["frame alice late two"], "opens under the older previous session, the first one");
  const [five] = alice.send(1335, bob, "five", ["03:3"]);
  const [six] = alice.send(1336, bob, "six", ["03:4"], "the relay delays this data message");
  alice.arrive(1340, bob, emptyOfBob, ["state bob"]);
  bob.arrive(1355, alice, five, ["frame alice five"], "opens under the newer previous session, the second one");

  // Of four sessions, bob holds the last three.
  alice.arrive(2200, bob, noSession, []);
  const [seven, fourth] = alice.send(2210, bob, "seven", ["03:0", "01#4"]);
  bob.arrive(2230, alice, seven, ["frame alice seven"]);
  const [toFourth] = bob.arrive(2231, alice, fourth, ["02#4"]);
  const [last] = alice.arrive(2250, bob, toFourth, ["03:0", "state bob"]);
  bob.arrive(2270, alice, last, ["state alice"], "a fourth session becomes current; the third and the second are the two previous ones");
  bob.arrive(2280, alice, latest, ["04"], "the first session is forgotten");
  bob.arrive(2290, alice, six, ["frame alice six"], "the second session is still held: opens under the older previous session");
});

scenario(15, "04 for a current session, and a restart", (side) => {
  const alice = side("alice"), bob = side("bob");
  meet(alice, bob);
  const [one] = alice.send(100, bob, "one", ["03:1"]);
  bob.arrive(120, alice, one, ["frame alice one"]);
  alice.arrive(200, bob, noSession, [], "a forged 04: the current session is doubted, nothing is deleted and nothing is sent");
  const [two] = alice.send(300, bob, "two", ["03:2"], "sending continues; the last initiation is less than a second old");
  bob.arrive(320, alice, two, ["frame alice two"]);
  const [three, initiation] = alice.send(1100, bob, "three", ["03:3", "01#2"], "the frame, then an initiation");
  bob.arrive(1120, alice, three, ["frame alice three"]);
  const [response] = bob.arrive(1121, alice, initiation, ["02#2"]);
  const [four] = alice.send(1130, bob, "four", ["03:4"], "sending continues under the doubted session until the new one is confirmed");
  const [empty] = alice.arrive(1141, bob, response, ["03:0", "state bob"]);
  bob.arrive(1150, alice, four, ["frame alice four"], "no frame is lost");
  bob.arrive(1161, alice, empty, ["state alice"]);
  const [five] = alice.send(2200, bob, "five", ["03:1"], "the new session is not doubted");
  bob.arrive(2220, alice, five, ["frame alice five"]);

  // Bob's app starts again with the same address and static key, and with no session.
  const again = side("bob after a restart", { as: "bob" });
  const [six] = alice.send(3000, bob, "six", ["03:2"]);
  const [none] = again.arrive(3020, alice, six, ["04"], "bob has no session after the restart");
  alice.arrive(3040, bob, none, []);
  const [sixth, third] = alice.send(3500, bob, "six", ["03:3", "01#3"], "the core sends the frame again");
  again.arrive(3520, alice, sixth, [], "no 04: the last one to this address is less than a second old");
  const [nextResponse] = again.arrive(3521, alice, third, ["02#3"]);
  const [confirming] = alice.arrive(3541, bob, nextResponse, ["03:0", "state bob"]);
  again.arrive(3561, alice, confirming, ["state alice"]);
  const [last] = alice.send(3600, bob, "six", ["03:1"]);
  again.arrive(3620, alice, last, ["frame alice six"], "frames arrive again");
  const [seven] = again.send(3700, alice, "seven", ["03:0"]);
  alice.arrive(3720, bob, seven, ["frame bob seven"]);
});

scenario(16, "a data message that arrives twice", (side) => {
  const alice = side("alice"), bob = side("bob");
  const [initiation] = alice.send(0, bob, "one", ["01#1"]);
  const [response] = bob.arrive(20, alice, initiation, ["02#1"]);
  const [empty] = alice.arrive(40, bob, response, ["03:0", "state bob"], "the relay delays the empty data message");
  const [one] = alice.send(50, bob, "one", ["03:1"]);
  bob.arrive(70, alice, one, ["frame alice one", "state alice"], "a data message with a frame confirms the session: the frame, then the request for the state");
  bob.arrive(80, alice, one, [], "the same data message again: no frame and no 04");
  bob.arrive(90, alice, empty, [], "the empty data message arrives late and opens: its frame is not passed to the core");
  bob.arrive(100, alice, empty, [], "again: no 04");
  const [two] = alice.send(110, bob, "two", ["03:2"]);
  bob.arrive(130, alice, two, ["frame alice two"]);
  bob.arrive(140, alice, two, [], "the data message with the highest counter again: no frame and no 04");
});

scenario(17, "silence", (side) => {
  const alice = side("alice"), bob = side("bob");
  cross(alice, bob);
  let old;
  for (let n = 1; n <= 7; n++) {
    const [a] = alice.send(n * 1000, bob, `a${n}`, [`03:${n - 1}`], n === 7 ? "more than 5 seconds of data messages under previous only: no initiation" : undefined);
    bob.arrive(n * 1000 + 20, alice, a, [`frame alice a${n}`]);
    const [b] = bob.send(n * 1000 + 500, alice, `b${n}`, [`03:${n - 1}`]);
    alice.arrive(n * 1000 + 520, bob, b, [`frame bob b${n}`]);
    old = b;
  }
  // From here on bob's core sends nothing.
  for (let n = 8; n <= 12; n++) alice.send(n * 1000, bob, `a${n}`, [`03:${n - 1}`], n === 8 ? "the count of the silence starts at this data message" : undefined);
  alice.arrive(12_500, bob, old, [], "a data message that opened before: it does not end the count");
  alice.send(12_999, bob, "a13", ["03:12"], "4,999 ms after the count started");
  const [, third] = alice.send(13_000, bob, "a14", ["03:13", "01#3"], "5,000 ms after the count started: the data message, then an initiation");

  const [toThird] = bob.arrive(14_000, alice, third, ["02#3"]);
  const [empty] = alice.arrive(15_000, bob, toThird, ["03:0", "state bob"], "the count starts at this empty data message");
  bob.arrive(15_020, alice, empty, ["state alice"]);
  alice.send(19_000, bob, "a15", ["03:1"], "4 seconds after the empty data message, the one before this: the count goes on");
  alice.send(19_999, bob, "a16", ["03:2"], "4,999 ms after the count started");
  const [, fourth] = alice.send(20_000, bob, "a17", ["03:3", "01#4"], "5,000 ms after the count started: the data message, then an initiation");
  const [b8] = bob.send(20_100, alice, "b8", ["03:0"]);
  alice.arrive(20_120, bob, b8, ["frame bob b8"], "the count ends");
  alice.send(21_000, bob, "a18", ["03:4", "01#4"], "the session stays doubted until another one becomes current: the started initiation again");

  // A pause of 5 seconds in which alice sends nothing, and 5 seconds of data messages after it.
  const [toFourth] = bob.arrive(21_020, alice, fourth, ["02#4"]);
  const [last] = alice.arrive(21_040, bob, toFourth, ["03:0", "state bob"], "the count starts at this empty data message");
  bob.arrive(21_060, alice, last, ["state alice"]);
  alice.send(26_040, bob, "a19", ["03:1"], "5,000 ms after the data message before it: the count starts again, and there is no initiation");
  for (let n = 1; n <= 4; n++) alice.send(26_040 + n * 1000, bob, `a${n + 19}`, [`03:${n + 1}`]);
  alice.send(31_039, bob, "a24", ["03:6"], "4,999 ms after the count started again");
  alice.send(31_040, bob, "a25", ["03:7", "01#5"], "5,000 ms after the count started again: the data message, then an initiation");

  // The core of alice sends an empty frame. It ends the count at bob, although it is not passed to his core.
  bob.send(31_100, alice, "b9", ["03:0"], "bob's count starts at this data message");
  const [nothing] = alice.send(31_500, bob, "", ["03:8"], "a frame of zero bytes from the core is sent like any other. The last initiation is less than a second old");
  bob.arrive(31_520, alice, nothing, [], "a data message with an empty frame: the count ends");
  bob.send(35_000, alice, "b10", ["03:1"], "the count starts again");
  bob.send(36_100, alice, "b11", ["03:2"], "5,000 ms after b9: no initiation");

  // The count starts again only after a pause of 5 seconds or more.
  bob.send(41_100, alice, "b12", ["03:3"], "5,000 ms after the data message before it: the count starts again");
  bob.send(46_099, alice, "b13", ["03:4"], "4,999 ms after the data message before it: the count goes on");
  bob.send(46_100, alice, "b14", ["03:5", "01#6"], "5,000 ms after the count started: the data message, then an initiation");
});

scenario(18, "the limits", (side) => {
  const bob = side("bob");
  const played = (name, address = addressOf(name)) => side(name, { address, played: true });
  let responses = 0;
  let initiations = 0;
  /** `one` sends an initiation, bob responds, and `one` reads the response. */
  const start = (at, one, note) => {
    const [initiation] = one.send(at, bob, "");
    const [response] = bob.arrive(at, one, initiation, [`02#${++responses}`], note);
    one.arrive(at, bob, response);
    return { initiation, expected: `02#${responses}` };
  };
  /** `one` sends a frame, and it arrives at bob. Returns the data message. */
  const deliver = (at, one, text, expected, note) => {
    const [message] = one.send(at, bob, text);
    bob.arrive(at, one, message, expected, note);
    return message;
  };
  /** Bob sends the first frame to a far side: an initiation. */
  const reach = (at, one, note) => bob.send(at, one, "x", [`01#${++initiations}`], note);

  // At most 4 far sides at one address. Heidi has another address, and her far side is used before the others.
  const heidi = played("heidi");
  const shared = addressOf("a shared address");
  const [carol, dave, erin, frank, grace] = ["carol", "dave", "erin", "frank", "grace"].map((name) => played(name, shared));
  const first = [heidi, carol, dave, erin, frank].map((one, n) => {
    start(n * 10, one, ["heidi's address has no other far side", "carol, dave, erin and frank share one address"][n]);
    return deliver(n * 10 + 5, one, "first", [`frame ${one.name} first`, `state ${one.name}`]);
  });
  const restarted = side("carol after a restart", { as: "carol", address: shared, played: true });
  start(46, restarted);
  deliver(47, restarted, "first", ["frame carol first", "state carol"], "a second session with carol: the first one becomes previous");
  start(52, grace, "a fifth key at one address: the unconfirmed session is not a far side");
  deliver(53, erin, "used", ["frame erin used"], "erin is still held");
  deliver(54, frank, "used", ["frame frank used"]);
  deliver(55, carol, "used", ["frame carol used"], "carol is used: a data message from her opens, here under previous");
  bob.send(56, dave, "used", ["03:0"], "dave is used: the core sends him a frame");
  bob.arrive(57, erin, first[3], [], "a data message of erin that opened before: it does not count as use");
  deliver(58, grace, "first", ["frame grace first", "state grace"], "the fifth far side at one address replaces erin, the one used longest ago at that address");
  deliver(60, erin, "x", ["04"], "erin is forgotten");
  for (const [n, one] of [frank, carol, dave, grace, heidi].entries()) deliver(61 + n, one, "held", [`frame ${one.name} held`], n === 0 ? "frank is still held, and so are carol, dave, grace and heidi" : undefined);

  // At most 256 far sides: the 5 above, and 251 that bob sends a frame to. Each of those has a started initiation.
  const far = Array.from({ length: 252 }, (_, n) => played(`far side ${n + 1}`));
  for (let n = 0; n < 251; n++) reach(100 + n, far[n]);
  bob.send(360, far[0], "x", [], "dropped, and the last initiation is less than a second old; far side 1 still counts as used");
  deliver(400, frank, "used", ["frame frank used"], "256 far sides are held, and carol is the one used longest ago");
  reach(410, far[251], "the 257th far side replaces carol");
  deliver(1100, carol, "x", ["04"], "carol is forgotten");
  deliver(1110, dave, "held", ["frame dave held"], "dave, the next one, is still held");
  const ivan = played("ivan");
  start(1200, ivan, "256 far sides are held, and an initiation removes none of them");
  deliver(1210, grace, "held", ["frame grace held"], "grace, the one used longest ago, is still held");
  deliver(1211, heidi, "held", ["frame heidi held"]);
  deliver(1220, ivan, "first", ["frame ivan first", "state ivan"], "the confirmed session makes a far side: it replaces far side 2");
  bob.send(1310, far[0], "x", ["01#1"], "far side 1 is still held: its started initiation again");
  reach(1320, far[1], "far side 2 was forgotten: a new initiation, and far side 3 is replaced");
  reach(1330, far[2], "far side 3 was forgotten: a new initiation, and far side 4 is replaced");
  const [sixth, seventh] = ["sixth", "seventh"].map((name) => played(`a ${name} key at the shared address`, shared));
  reach(1340, sixth, "the fourth far side at the shared address: far side 5 is replaced");
  reach(1350, seventh, "the fifth one: it replaces frank, the one used longest ago at that address");
  bob.send(1360, far[5], "x", ["01#6"], "far side 6, the one used longest ago of all, is still held");
  deliver(2200, frank, "x", ["04"], "frank is forgotten");

  // At most 64 unconfirmed sessions, one per address, each for 30 seconds. 256 far sides are held.
  const guests = Array.from({ length: 67 }, (_, n) => played(`guest ${n + 1}`));
  const started = guests.slice(0, 65).map((one, n) => start(3000 + n, one));
  bob.send(3100, far[6], "x", ["01#7"], "65 initiations removed no far side: far side 7, the one used longest ago, is still held");
  deliver(3110, guests[0], "x", ["04"], "the 65th unconfirmed session replaced the oldest, the one of guest 1");
  const other = played("another key at the address of guest 3", guests[2].address);
  start(3115, other, "a second initiation from the address of guest 3: it replaces only the unconfirmed session at that address");
  deliver(3120, guests[1], "first", ["frame guest 2 first", "state guest 2"], "the unconfirmed session of guest 2, the oldest, was still held; 63 are left");
  deliver(3140, guests[2], "x", ["04"], "the unconfirmed session of guest 3 is forgotten");
  start(3150, guests[65], "the 64th unconfirmed session");
  start(3160, guests[66], "one more: it replaces the oldest, the one of guest 4");
  deliver(3170, guests[3], "x", ["04"], "the unconfirmed session of guest 4 is forgotten");
  deliver(3180, other, "first", [`frame ${other.name} first`, `state ${other.name}`], "the replaced session at the address of guest 3 is not the oldest");
  // Three more keys at heidi's address have a started initiation, and nothing else.
  for (const n of [2, 3, 4]) reach(3200 + n, played(`key ${n} at heidi's address`, heidi.address), n === 2 ? "heidi's address has four far sides after this step and the next two" : undefined);
  bob.arrive(20_000, guests[5], started[5].initiation, [started[5].expected], "the same initiation again: the 30 seconds still count from the first time it arrived");
  deliver(3004 + 29_999, guests[4], "first", ["frame guest 5 first", "state guest 5"], "29,999 ms after the initiation");
  deliver(3005 + 30_000, guests[5], "x", ["04"], "30,000 ms after the initiation: the unconfirmed session is forgotten");
  reach(34_000, played("key 5 at heidi's address", heidi.address), "a fifth key at heidi's address: the three started initiations there are forgotten, and their far sides with them");
  deliver(34_010, heidi, "held", ["frame heidi held"], "heidi is still held: the new far side replaced none");

  // What is forgotten with a far side, and what does not count as use.
  const row = addressOf("another shared address");
  const [kim, leo, mia, nick, olga] = ["kim", "leo", "mia", "nick", "olga"].map((name) => played(name, row));
  const [toKim] = reach(35_000, kim, "kim, leo, mia and nick share one address");
  reach(35_001, leo);
  const [toMia] = reach(35_002, mia);
  reach(35_003, nick);
  const [ofKim] = kim.arrive(35_005, bob, toKim);
  const [emptyOfBob] = bob.arrive(35_010, kim, ofKim, ["03:0", "state kim"], "a response that opens does not count as use");
  kim.arrive(35_015, bob, emptyOfBob);
  reach(35_020, olga, "the fifth far side at this address replaces kim, the one used longest ago");
  deliver(35_030, kim, "x", ["04"], "kim is forgotten");
  reach(35_040, kim, "the limit of one initiation a second was forgotten with the far side: another initiation 40 ms after the last one");

  // After these steps, mia is the one used longest ago at this address, and she gets the only current session there.
  // None of the three inputs that follow counts as use of her far side.
  const [initiationOfMia] = mia.send(35_045, bob, "");
  const [ofMia] = mia.arrive(35_045, bob, toMia);
  mia.arrive(35_050, bob, ...bob.arrive(35_050, mia, ofMia, ["03:0", "state mia"]));
  bob.arrive(35_060, mia, initiationOfMia, [`02#${++responses}`], "an initiation with mia's key from her address does not count as use");
  bob.arrive(35_070, mia, noSession, [], "an 04 that doubts the current session with mia does not count as use");
  bob.send(35_080, mia, Buffer.alloc(65_511), [], "a frame that is dropped for its size does not count as use");
  reach(35_090, leo, "the fifth far side at this address: it replaces mia, the one used longest ago");
  deliver(35_100, mia, "x", [], "mia is forgotten, because none of the three inputs before that counted as use. The last 04 to this address is less than a second old");

  // 04: at most one a second per address, to at most 64 addresses a second.
  const strangers = Array.from({ length: 66 }, (_, n) => ({ address: addressOf(`stranger ${n + 1}`) }));
  const unknown = dataMessage(sha256("a key of nobody"), 0, Buffer.alloc(0));
  bob.arrive(36_000, strangers[0], unknown, ["04"]);
  bob.arrive(36_999, strangers[0], unknown, [], "999 ms after the last 04 to this address");
  bob.arrive(37_000, strangers[0], unknown, ["04"], "1,000 ms after the last 04 to this address");
  bob.arrive(39_500, strangers[0], unknown, ["04"]);
  for (let n = 1; n < 64; n++) bob.arrive(40_000 + n, strangers[n], unknown, ["04"]);
  bob.arrive(40_064, strangers[64], unknown, [], "64 addresses received an 04 in the last second");
  bob.arrive(40_500, strangers[64], unknown, ["04"], "the 04 at 39,500 is one second old: 63 addresses count");
  bob.arrive(40_501, strangers[65], unknown, [], "64 addresses count again");

  // A started initiation: at most one a second is sent, and it is kept for 30 seconds.
  const alice = side("alice");
  const [judy, mike] = [played("judy"), played("mike")];
  const [toJudy] = alice.send(50_000, judy, "x", [`01#${++initiations}`]);
  const [toMike] = alice.send(50_001, mike, "x", [`01#${++initiations}`], "each far side has a separate started initiation");
  alice.send(50_999, judy, "x", [], "999 ms after the last initiation to this far side");
  alice.send(51_000, judy, "x", [`01#${initiations - 1}`], "1,000 ms: the started initiation again, with the same bytes");
  alice.send(51_500, judy, "x", [], "500 ms after the last initiation to this far side");
  alice.send(65_000, mike, "x", [`01#${initiations}`], "the same bytes: the 30 seconds still count from the first time it was sent");
  const [ofJudy] = judy.arrive(79_990, alice, toJudy);
  const [ofMike] = mike.arrive(79_990, alice, toMike);
  alice.arrive(79_999, judy, ofJudy, ["03:0", "state judy"], "29,999 ms after it was made, the started initiation is still held");
  alice.arrive(80_001, mike, ofMike, [], "30,000 ms after it was made, the started initiation is forgotten");
  alice.send(80_002, mike, "x", [`01#${++initiations}`], "another initiation, with another ephemeral key");
});

scenario(19, "the sender's limit", (side) => {
  const alice = side("alice", { dataMessages: 3 }), bob = side("bob");
  meet(alice, bob);
  const [one] = alice.send(1100, bob, "one", ["03:1"]);
  const [two] = alice.send(1110, bob, "two", ["03:2"], "the third and last data message of this session");
  const [initiation] = alice.send(1120, bob, "three", ["01#2"], "the limit is reached: the frame is dropped and an initiation is sent");
  alice.send(1130, bob, "three", [], "dropped; the last initiation is less than a second old");
  bob.arrive(1140, alice, one, ["frame alice one"]);
  bob.arrive(1141, alice, two, ["frame alice two"]);
  const [response] = bob.arrive(1142, alice, initiation, ["02#2"]);
  const [four] = bob.send(1150, alice, "four", ["03:0"]);
  alice.arrive(1160, bob, four, ["frame bob four"], "the session still receives");
  const [empty] = alice.arrive(1162, bob, response, ["03:0", "state bob"]);
  const [three] = alice.send(1170, bob, "three", ["03:1"], "the new session counts from 0");
  bob.arrive(1182, alice, empty, ["state alice"]);
  bob.arrive(1190, alice, three, ["frame alice three"]);
});

scenario(20, "the age of a session, and a clock that is set back", (side) => {
  const HOUR = 3_600_000;
  // Carol and dave start at the same time, and the relay delays dave's empty data message. Until it arrives, carol
  // completes two handshakes. Then the session that dave started becomes current at carol, although it is the oldest: she
  // derived its keys at 20, and those of the two previous sessions at 1050 and at 41.
  const carol = side("carol"), dave = side("dave");
  const [fromDave] = dave.send(0, carol, "first", ["01#1"]);
  const [fromCarol] = carol.send(1, dave, "first", ["01#2"]);
  const [toDave] = carol.arrive(20, dave, fromDave, ["02#1"]);
  const [toCarol] = dave.arrive(21, carol, fromCarol, ["02#2"]);
  const [delayed] = dave.arrive(40, carol, toDave, ["03:0", "state carol"], "the relay delays the empty data message");
  const [emptyOfCarol] = carol.arrive(41, dave, toCarol, ["03:0", "state dave"]);
  dave.arrive(61, carol, emptyOfCarol, ["state carol"]);
  const [old] = dave.send(70, carol, "old", ["03:0"], "the relay delays this data message for two hours");

  // Alice derived the keys at 140, when the response arrived, and bob at 120, when the initiation arrived.
  const alice = side("alice"), bob = side("bob");
  meet(alice, bob, 100, 3);

  carol.arrive(1000, dave, noSession, []);
  const [, again] = carol.send(1010, dave, "second", ["03:1", "01#4"]);
  const [toAgain] = dave.arrive(1030, carol, again, ["02#4"]);
  carol.arrive(1050, dave, toAgain, ["03:0", "state dave"]);
  carol.arrive(1100, dave, delayed, ["state dave"], "the oldest of three sessions becomes current; the other two are the previous ones");
  const [oldOfCarol] = carol.send(1110, dave, "old one", ["03:0"], "the relay delays this data message for two hours");

  const [late] = alice.send(HOUR + 130, bob, "late one", ["03:1"], "the relay delays this data message for an hour");
  const [later] = alice.send(HOUR + 140, bob, "late two", ["03:2"], "exactly one hour: no initiation. The relay delays this data message too");
  const [three, initiation] = alice.send(HOUR + 141, bob, "three", ["03:3", "01#5"], "one hour and 1 ms: the data message, then an initiation");
  bob.arrive(HOUR + 161, alice, three, ["frame alice three"]);
  const [response] = bob.arrive(HOUR + 162, alice, initiation, ["02#5"]);
  const [empty] = alice.arrive(HOUR + 182, bob, response, ["03:0", "state bob"]);
  bob.arrive(HOUR + 202, alice, empty, ["state alice"]);

  const [another] = carol.send(2 * HOUR + 30, dave, "third", ["01#6"], "carol's current session is forgotten. Both previous sessions are still held, but nothing is sent under them");
  const [toAnother] = dave.arrive(2 * HOUR + 32, carol, another, ["02#6"]);
  carol.arrive(2 * HOUR + 35, dave, toAnother, ["03:0", "state dave"], "there is no old current session: both previous sessions stay");
  dave.arrive(2 * HOUR + 40, carol, oldOfCarol, ["frame carol old one"], "dave derived the keys of his current session at 21, so it is forgotten. All that he holds for carol is one previous session, exactly two hours old");
  carol.arrive(2 * HOUR + 41, dave, old, ["frame dave old"], "exactly two hours: opens under the older previous session");
  bob.arrive(2 * HOUR + 120, alice, late, ["frame alice late one"], "exactly two hours: opens under previous");
  bob.arrive(2 * HOUR + 121, alice, later, ["04"], "two hours and 1 ms: the first session is forgotten");
  const [four] = bob.send(3 * HOUR + 162, alice, "four", ["03:0", "01#7"], "the first frame that bob sends in this session: exactly two hours, so it is still held and older than one hour");
  alice.arrive(3 * HOUR + 182, bob, four, ["frame bob four"], "exactly two hours: opens under current");
  alice.send(3 * HOUR + 183, bob, "six", ["01#8"], "two hours and 1 ms: the session is forgotten. The frame is dropped and an initiation is sent");

  // Alice's clock is set back by more than two hours, then by another second, and goes on from there.
  const elsewhere = { address: addressOf("somebody else") };
  const unknown = dataMessage(sha256("a key of nobody"), 0, Buffer.alloc(0));
  const clockSetBack = { clockSetBack: true };
  alice.arrive(3 * HOUR + 200, elsewhere, unknown, ["04"]);
  alice.arrive(3 * HOUR + 5000, bob, noSession, [], "no current session: nothing changes. The last input before the clock is set back");
  alice.send(HOUR, bob, "six", ["01#8"], "the clock was set back: no time passed since the input before, so 4,817 ms after the last initiation", clockSetBack);
  alice.arrive(HOUR - 1000, elsewhere, unknown, ["04"], "the clock was set back again: no time passed, so 4,800 ms after the last 04 to this address", clockSetBack);
  alice.send(HOUR - 1, bob, "six", [], "999 ms after the last initiation", clockSetBack);
  alice.arrive(HOUR - 1, elsewhere, unknown, [], "999 ms after the last 04 to this address", clockSetBack);
  alice.send(HOUR, bob, "six", ["01#8"], "1,000 ms after the last initiation: time goes on while the clock is behind", clockSetBack);
  alice.arrive(HOUR, elsewhere, unknown, ["04"], "1,000 ms after the last 04 to this address", clockSetBack);

  // An input that is dropped counts for the time like any other. Each of these has a later time than both inputs next
  // to it, or an earlier one, so 200 ms are missing at the last step if one of them does not count.
  alice.arrive(HOUR + 300, bob, Buffer.from([0]), [], "the type byte 00: 300 ms after the last initiation", clockSetBack);
  alice.arrive(HOUR + 100, bob, Buffer.from([INITIATION]), [], "an initiation of 1 byte: still 300 ms, because the clock was set back", clockSetBack);
  alice.send(HOUR + 400, { address: bob.address, key: alice.key }, "x", [], "the own key of this side: 600 ms", clockSetBack);
  alice.send(HOUR + 200, { address: bob.address, key: topBitSet(bob.key) }, "x", [], "a key that is not canonical: still 600 ms", clockSetBack);
  alice.send(HOUR + 500, bob, Buffer.alloc(65_511), [], "one byte more than the largest frame: 900 ms", clockSetBack);
  alice.send(HOUR + 300, bob, "six", [], "still 900 ms after the last initiation", clockSetBack);
  alice.send(HOUR + 400, bob, "six", ["01#8"], "1,000 ms after the last initiation: each dropped input counted for the time", clockSetBack);
});

scenario(21, "inputs that are dropped", (side) => {
  const alice = side("alice"), bob = side("bob");
  alice.send(0, { address: bob.address, key: alice.key }, "x", [], "the own key of this side");
  alice.send(1, { address: bob.address, key: topBitSet(bob.key) }, "x", [], "the key is not canonical: its top bit is set");
  alice.send(2, { address: bob.address, key: unhex(`f6${"ff".repeat(30)}7f`) }, "x", [], "the key is not canonical: 2^255 - 10");
  const { initiation, response } = meet(alice, bob, 10);
  const keys = respond({ prologue: PROLOGUE, staticPrivate: bob.staticPrivate, ephemeralPrivate: KNOWN.bob.firstEphemeral, initiation });

  // The session is doubted and the last initiation is more than a second old, so a frame that is sent has an initiation.
  alice.arrive(1200, bob, noSession, []);
  alice.send(1210, bob, Buffer.alloc(65_511), [], "one byte more than the largest frame: no data message and no initiation");
  const [, second] = alice.send(1220, bob, Buffer.alloc(65_510), ["03:1", "01#2"], "the largest frame; the dropped one used no counter");
  bob.arrive(1230, alice, dataMessage(keys.toResponder, 2, Buffer.alloc(0)), [], "a frame of zero bytes: not passed to the core");

  const longer = (payload) => Buffer.concat([payload, Buffer.alloc(1)]);
  const shorter = (payload) => payload.subarray(0, -1);
  const [nextResponse] = bob.arrive(1240, alice, second, ["02#2"]);
  bob.arrive(1300, alice, Buffer.alloc(0), [], "0 bytes");
  bob.arrive(1301, alice, Buffer.from([0]), [], "the type byte 00");
  bob.arrive(1302, alice, Buffer.concat([Buffer.from([5]), Buffer.alloc(24)]), [], "the type byte 05");
  bob.arrive(1303, alice, shorter(initiation), [], "an initiation of 96 bytes");
  bob.arrive(1304, alice, longer(initiation), [], "an initiation of 98 bytes");
  bob.arrive(1305, alice, dataMessage(keys.toResponder, 3, Buffer.alloc(0)).subarray(0, 24), [], "a data message of 24 bytes: no 04");
  bob.arrive(1306, alice, longer(noSession), [], "an 04 of 2 bytes");
  bob.arrive(1307, { address: addressOf("somebody else") }, Buffer.concat([Buffer.from([DATA]), Buffer.alloc(8 + 65_511 + 16)]), ["04"], "a data message with a frame of 65,511 bytes: read like any other, and it opens under no session");
  bob.send(1310, alice, "one", ["03:0"], "the 04 of 2 bytes changed nothing: no initiation");
  alice.arrive(1320, bob, shorter(nextResponse), [], "a response of 48 bytes");
  alice.arrive(1321, bob, longer(nextResponse), [], "a response of 50 bytes");
  alice.arrive(1322, bob, dataMessage(keys.toInitiator, 2n ** 64n - 1n, Buffer.from("portals")), [], "the counter 2^64 - 1: no frame and no 04");
  alice.arrive(1330, bob, nextResponse, ["03:0", "state bob"]);
  alice.arrive(1340, bob, response, [], "the first response: there is no started initiation");

  // Alice holds four far sides at bob's address, and bob is the one used longest ago. No far side is held for a frame that
  // is dropped because of its key, so bob is not replaced.
  for (const n of [1, 2, 3]) alice.send(1350 + n, side(`key ${n} at bob's address`, { address: bob.address, played: true }), "x", [`01#${n + 2}`]);
  alice.send(1360, { address: bob.address, key: alice.key }, "x", [], "the own key of this side");
  alice.send(1361, { address: bob.address, key: topBitSet(bob.key) }, "x", [], "a key that is not canonical");
  alice.send(1362, { address: bob.address, key: Buffer.alloc(32) }, "x", [], "a key with which every DH result is zero: no initiation to it can be written (an ephemeral key may have been requested)");
  const [two] = bob.send(1370, alice, "two", ["03:1"]);
  alice.arrive(1390, bob, two, ["frame bob two"], "bob is still held");
  bob.arrive(1400, alice, dataMessage(keys.toResponder, 2n ** 64n - 2n, Buffer.from("x")), ["frame alice x"], "what is not dropped: the counter 2^64 - 2, and a frame of 1 byte");
});

scenario(22, "the far side of a frame", (side) => {
  // Alice and carol send from one address.
  const alice = side("alice"), bob = side("bob"), carol = side("carol", { address: alice.address });
  meet(alice, bob);
  const [initiation] = carol.send(100, bob, "one", ["01#2"]);
  const [response] = bob.arrive(120, carol, initiation, ["02#2"]);
  const [empty] = carol.arrive(140, bob, response, ["03:0", "state bob"]);
  bob.arrive(160, carol, empty, ["state carol"], "the far side is carol's: the key is the one of the session");
  const [one] = alice.send(200, bob, "from alice", ["03:1"]);
  const [two] = carol.send(201, bob, "from carol", ["03:1"]);
  bob.arrive(220, alice, one, ["frame alice from alice"]);
  bob.arrive(221, carol, two, ["frame carol from carol"], "the same address and another key");
  const [three] = alice.send(300, bob, "three", ["03:2"]);
  bob.arrive(320, { address: addressOf("somebody else") }, three, ["04"], "alice's data message from another address: no session there, and no frame of alice");
  bob.arrive(330, alice, three, ["frame alice three"]);

  // An 04 concerns only the far sides at its address. Bob starts a handshake with both of them, and each response is
  // decrypted under the initiation that it belongs to.
  const dave = side("dave", { played: true });
  const [ofDave] = dave.send(400, bob, "");
  dave.arrive(420, bob, ...bob.arrive(420, dave, ofDave, ["02#3"], "dave has another address"));
  bob.arrive(440, dave, ...dave.send(440, bob, "six"), ["frame dave six", "state dave"]);
  bob.arrive(1200, alice, noSession, [], "both current sessions at this address are doubted");
  const [, toAlice] = bob.send(1210, alice, "four", ["03:0", "01#3"]);
  const [, toCarol] = bob.send(1211, carol, "five", ["03:0", "01#4"]);
  bob.send(1212, dave, "seven", ["03:0"], "the session with the far side at another address is not doubted");
  const [ofAlice] = alice.arrive(1230, bob, toAlice, ["02#4"]);
  const [ofCarol] = carol.arrive(1231, bob, toCarol, ["02#5"]);
  bob.arrive(1250, carol, ofCarol, ["03:0", "state carol"]);
  bob.arrive(1251, alice, ofAlice, ["03:0", "state alice"]);

  // Bob sent to carol after he sent to alice, so the far side at this address that was used longest ago is alice's.
  const [eight] = carol.send(1260, bob, "eight", ["03:2"]);
  bob.arrive(1280, carol, eight, ["frame carol eight"], "the far side is carol's, although alice's was used longer ago");

  // One key at two addresses is two far sides, each with its own sessions.
  const moved = side("alice at another address", { as: "alice", address: addressOf("another address of alice"), played: true });
  const [ofMoved] = moved.send(1300, bob, "");
  moved.arrive(1300, bob, ...bob.arrive(1300, moved, ofMoved, ["02#6"], "an unconfirmed session with alice's key at another address"));
  const [nine] = moved.send(1310, bob, "nine");
  bob.arrive(1310, { address: addressOf("nobody") }, nine, ["04"], "from a third address, which has no session: the data message is not tried under the unconfirmed session of another address");
  bob.arrive(1320, moved, nine, [`frame ${moved.name} nine`, `state ${moved.name}`], "the far side is at the address of the session, and not at the other address with alice's key");
  bob.send(1330, moved, "ten", ["03:0"], "the session with alice's key at this address");
  bob.send(1331, alice, "eleven", ["03:1"], "the session with alice's key at her first address");

  // Two keys that differ in a single late byte are two keys.
  const byte30 = (change) => Buffer.concat([bob.key.subarray(0, 30), Buffer.from([bob.key[30] ^ change]), bob.key.subarray(31)]);
  const near = addressOf("an address with keys like bob's");
  bob.send(1340, { address: near, key: byte30(1) }, "x", ["01#5"], "a key that differs from bob's own key only in byte 30");
  bob.send(1341, { address: near, key: byte30(2) }, "x", ["01#6"], "a key that differs from the one before only in byte 30: another far side");
});

// ── the file ─────────────────────────────────────────────────────────────────

const main = () => {
  const lines = (list, indent) => list.map((line) => `${indent}${line}`).join(",\n");
  const written = scenarios.map(record).map(({ test, name, sides, steps }) => `    {
      "test": ${test},
      "name": ${JSON.stringify(name)},
      "sides": {
${lines(Object.entries(sides).map(([side, one]) => `${JSON.stringify(side)}: ${JSON.stringify(one)}`), "        ")}
      },
      "steps": [
${lines(steps.map((step) => JSON.stringify(step)), "        ")}
      ]
    }`);
  console.log(`{\n  "scenarios": [\n${written.join(",\n")}\n  ]\n}`);
};

// Links in the path are resolved, so that the script also runs through a linked folder.
if (process.argv[1] !== undefined && fs.existsSync(process.argv[1]) && fs.realpathSync(process.argv[1]) === import.meta.filename) main();

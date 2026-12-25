// Copyright (c) 2026 ceil.dev
// SPDX-License-Identifier: MIT

// Reference for the relay encryption: Noise_IK_25519_AESGCM_SHA256 with a prologue, messages with a type byte, and
// data messages with an explicit counter. Node 22, built-in `crypto` only. Run: node e2ee-ref.mjs > vectors.json
// Check: node e2ee-ref.mjs | cmp - vectors.json
// It is written for producing and checking test vectors, not for use in an app.
import crypto from "node:crypto";
import fs from "node:fs";

export const hex = (bytes) => Buffer.from(bytes).toString("hex");
export const unhex = (text) => Buffer.from(text, "hex");
const b64url = (bytes) => Buffer.from(bytes).toString("base64url");
const cat = (...parts) => Buffer.concat(parts.map((part) => Buffer.from(part)));

/** Thrown for a key text or a message that is refused. `check` names the check that refused it. */
class Refused extends Error {
  constructor(check) {
    super(`refused by the check: ${check}`);
    this.check = check;
  }
}

/** Runs a function that may refuse its input. Returns `{ value }`, or `{ refusedBy }` with the name of the check. Any
 * other error is a fault of the script and is thrown. */
export const attempt = (run) => {
  try {
    return { value: run() };
  } catch (error) {
    if (error instanceof Refused) return { refusedBy: error.check };
    throw error;
  }
};

// ── primitives ───────────────────────────────────────────────────────────────

const PKCS8 = unhex("302e020100300506032b656e04220420");
const SPKI = unhex("302a300506032b656e032100");
const privateKey = (raw) => crypto.createPrivateKey({ key: cat(PKCS8, raw), format: "der", type: "pkcs8" });
const publicKey = (raw) => crypto.createPublicKey({ key: cat(SPKI, raw), format: "der", type: "spki" });
export const publicOf = (rawPrivate) =>
  crypto.createPublicKey(privateKey(rawPrivate)).export({ format: "der", type: "spki" }).subarray(-32);
/** X25519. The comparison below refuses a result of 32 zero bytes. Node throws instead of returning that result, so its
 * error is turned back into the result first. `without: "zero"` skips the comparison. */
export const dh = (rawPrivate, rawPublic, without) => {
  let shared;
  try {
    shared = crypto.diffieHellman({ privateKey: privateKey(rawPrivate), publicKey: publicKey(rawPublic) });
  } catch (error) {
    if (error.code !== "ERR_OSSL_FAILED_DURING_DERIVATION") throw error;
    shared = Buffer.alloc(32);
  }
  if (without !== "zero" && shared.every((byte) => byte === 0)) throw new Refused("zero");
  return shared;
};

const sha256 = (data) => crypto.createHash("sha256").update(data).digest();
const hmac = (key, data) => crypto.createHmac("sha256", key).update(data).digest();
/** Noise HKDF with two outputs. */
const hkdf2 = (chainingKey, input) => {
  const temp = hmac(chainingKey, input);
  const first = hmac(temp, Buffer.from([1]));
  const second = hmac(temp, cat(first, [2]));
  return [first, second];
};
/** The AES-GCM nonce of Noise: four zero bytes, then the counter as 64 bits, big-endian. */
const nonce = (counter) => {
  const out = Buffer.alloc(12);
  out.writeBigUInt64BE(BigInt(counter), 4);
  return out;
};
export const encrypt = (key, counter, ad, plaintext) => {
  const cipher = crypto.createCipheriv("aes-256-gcm", key, nonce(counter));
  cipher.setAAD(ad);
  return cat(cipher.update(plaintext), cipher.final(), cipher.getAuthTag());
};
export const decrypt = (key, counter, ad, encrypted) => {
  if (encrypted.length < 16) throw new Refused("size");
  const decipher = crypto.createDecipheriv("aes-256-gcm", key, nonce(counter));
  decipher.setAAD(ad);
  decipher.setAuthTag(encrypted.subarray(encrypted.length - 16));
  const plaintext = decipher.update(encrypted.subarray(0, encrypted.length - 16));
  try {
    return cat(plaintext, decipher.final());
  } catch {
    throw new Refused("authentication");
  }
};

// ── the Noise symmetric state ────────────────────────────────────────────────

const NAME = "Noise_IK_25519_AESGCM_SHA256";

const stateOf = ({ h, ck, k, n }) => {
  const mixHash = (data) => void (h = sha256(cat(h, data)));
  return {
    mixHash,
    mixKey: (input) => {
      [ck, k] = hkdf2(ck, input);
      n = 0;
    },
    encryptAndHash: (plaintext) => {
      const out = k === undefined ? Buffer.from(plaintext) : encrypt(k, n++, h, plaintext);
      mixHash(out);
      return out;
    },
    decryptAndHash: (data) => {
      const out = k === undefined ? Buffer.from(data) : decrypt(k, n++, h, data);
      mixHash(data);
      return out;
    },
    split: () => hkdf2(ck, Buffer.alloc(0)),
    hash: () => h,
    copy: () => stateOf({ h, ck, k, n }),
  };
};

const symmetric = (prologue, responderStatic) => {
  // The name is 28 bytes, under the hash length: padded with zero bytes to 32.
  const name = cat(Buffer.from(NAME, "ascii"), Buffer.alloc(32 - NAME.length));
  const state = stateOf({ h: name, ck: name, n: 0 });
  state.mixHash(prologue);
  state.mixHash(responderStatic); // the pre-message of IK: `<- s`
  return state;
};

// ── keys and payloads ────────────────────────────────────────────────────────

/** Whether a key is canonical: 32 bytes that, read as a little-endian number, are below 2^255 - 19. */
export const canonical = (key) => key.length === 32 && BigInt(`0x${hex(Buffer.from(key).reverse())}`) < 2n ** 255n - 19n;

/** A public key as a link writes it: base64url without padding, 43 characters. Refuses a text that is not the one
 * writing of a canonical key. */
export const keyOfText = (text) => {
  if (!/^[A-Za-z0-9_-]{43}$/.test(text)) throw new Refused("text");
  const key = Buffer.from(text, "base64url");
  if (!canonical(key)) throw new Refused("canonical");
  if (b64url(key) !== text) throw new Refused("text");
  return key;
};

export const INITIATION = 1;
export const RESPONSE = 2;
export const DATA = 3;
export const NO_SESSION = 4;

/** The type of a payload, or undefined for one that is dropped without being decrypted: another type byte,
 * a size that the type does not allow, or a data message with the counter 2^64 - 1. */
export const typeOf = (payload) => {
  const allowed = {
    [INITIATION]: payload.length === 97,
    [RESPONSE]: payload.length === 49,
    [DATA]: payload.length >= 25 && payload.readBigUInt64BE(1) !== 2n ** 64n - 1n,
    [NO_SESSION]: payload.length === 1,
  };
  return allowed[payload[0]] ? payload[0] : undefined;
};

// ── the handshake ────────────────────────────────────────────────────────────

export const PROLOGUE = Buffer.from("portals-relay-e2ee/1", "ascii");

/** The initiator writes the initiation: `-> e, es, s, ss` with an empty payload. */
export const initiate = ({ prologue, staticPrivate, ephemeralPrivate, responderStatic, payload = Buffer.alloc(0) }) => {
  const state = symmetric(prologue, responderStatic);
  const e = publicOf(ephemeralPrivate);
  state.mixHash(e);
  state.mixKey(dh(ephemeralPrivate, responderStatic)); // es
  const s = state.encryptAndHash(publicOf(staticPrivate));
  state.mixKey(dh(staticPrivate, responderStatic)); // ss
  const encrypted = state.encryptAndHash(payload);
  return { message: cat([INITIATION], e, s, encrypted), state };
};

/** Writes an initiation from chosen values: the ephemeral public key, the results of `es` and `ss`, the writing of the
 * static key, and the payload. With `staticTagChanged`, the first byte of the tag over the static key is changed before
 * it is hashed, so the last tag is right. `initiate` never writes such an initiation, but another program can. */
export const craftInitiation = ({ prologue, responderStatic, ephemeralPublic, es, staticWritten, ss, payload = Buffer.alloc(0), staticTagChanged = false }) => {
  const state = symmetric(prologue, responderStatic);
  state.mixHash(ephemeralPublic);
  state.mixKey(es);
  const s = state.copy().encryptAndHash(staticWritten);
  if (staticTagChanged) s[32] ^= 1;
  state.mixHash(s);
  state.mixKey(ss);
  const encrypted = state.encryptAndHash(payload);
  return { message: cat([INITIATION], ephemeralPublic, s, encrypted), state };
};

/** The responder reads the initiation and writes the response: `<- e, ee, se` with an empty payload. The ephemeral key
 * is requested from `ephemeral` only after the initiation was decrypted and its static key passed both checks. */
// `without` switches off one check (`size`, `zero`, `canonical` or `own`), to show which check refuses an initiation.
// The handshake messages of the published Noise vectors carry payloads, so they are read without the check `size`.
export const respond = ({ prologue, staticPrivate, ephemeralPrivate, ephemeral = () => ephemeralPrivate, initiation, payload = Buffer.alloc(0), without }) => {
  if (without !== "size" && typeOf(initiation) !== INITIATION) throw new Refused("size");
  const own = publicOf(staticPrivate);
  const state = symmetric(prologue, own);
  const e = initiation.subarray(1, 33);
  state.mixHash(e);
  state.mixKey(dh(staticPrivate, e, without)); // es
  const initiatorStatic = state.decryptAndHash(initiation.subarray(33, 81));
  state.mixKey(dh(staticPrivate, initiatorStatic, without)); // ss
  const read = state.decryptAndHash(initiation.subarray(81));
  if (without !== "canonical" && !canonical(initiatorStatic)) throw new Refused("canonical");
  if (without !== "own" && initiatorStatic.equals(own)) throw new Refused("own");
  const ownEphemeral = ephemeral();
  const ownEphemeralPublic = publicOf(ownEphemeral);
  state.mixHash(ownEphemeralPublic);
  state.mixKey(dh(ownEphemeral, e, without)); // ee
  state.mixKey(dh(ownEphemeral, initiatorStatic, without)); // se
  const encrypted = state.encryptAndHash(payload);
  const [toResponder, toInitiator] = state.split();
  return { message: cat([RESPONSE], ownEphemeralPublic, encrypted), initiatorStatic, read, toResponder, toInitiator, hash: state.hash() };
};

/** Writes a response from chosen values: the state after the initiation, the ephemeral public key, the results of `ee`
 * and `se`, and the payload. `respond` never writes such a response, but another program can. */
const craftResponse = ({ state: initiated, ephemeralPublic, ee, se, payload = Buffer.alloc(0) }) => {
  const state = initiated.copy();
  state.mixHash(ephemeralPublic);
  state.mixKey(ee);
  state.mixKey(se);
  return cat([RESPONSE], ephemeralPublic, state.encryptAndHash(payload));
};

/** The initiator reads the response, on a copy of its state: a response that cannot be decrypted changes nothing.
 * `without` switches off the check `size` or `zero`, as in `respond`. */
export const finish = ({ state: started, staticPrivate, ephemeralPrivate, response, without }) => {
  if (without !== "size" && typeOf(response) !== RESPONSE) throw new Refused("size");
  const state = started.copy();
  const e = response.subarray(1, 33);
  state.mixHash(e);
  state.mixKey(dh(ephemeralPrivate, e, without)); // ee
  state.mixKey(dh(staticPrivate, e, without)); // se
  const read = state.decryptAndHash(response.subarray(33));
  const [toResponder, toInitiator] = state.split();
  return { read, toResponder, toInitiator, hash: state.hash() };
};

// ── data messages ────────────────────────────────────────────────────────────

/** A data message: the type, the counter as 64 bits big-endian, then the encrypted frame. No associated data. */
export const dataMessage = (key, counter, frame) => {
  const head = Buffer.alloc(9);
  head[0] = DATA;
  head.writeBigUInt64BE(BigInt(counter), 1);
  return cat(head, encrypt(key, counter, Buffer.alloc(0), frame));
};
export const readData = (key, message) => {
  if (typeOf(message) !== DATA) throw new Refused("payload");
  const counter = message.readBigUInt64BE(1);
  return { counter, frame: decrypt(key, counter, Buffer.alloc(0), message.subarray(9)) };
};

/** The receiver's memory of one key. `accept` returns whether the counter of a decrypted message is
 * accepted, and remembers it if so. Bit `n` of `decrypted` states whether the message with the counter `highest - n`
 * was decrypted. */
export const createMemory = () => {
  let highest;
  let decrypted = 0n;
  return {
    accept: (counter) => {
      if (highest === undefined || counter > highest) {
        const advance = highest === undefined ? 64n : counter - highest;
        decrypted = advance < 64n ? BigInt.asUintN(64, decrypted << advance) | 1n : 1n;
        highest = counter;
        return true;
      }
      const below = highest - counter;
      if (below >= 64n || (decrypted >> below) & 1n) return false;
      decrypted |= 1n << below;
      return true;
    },
  };
};

/** Reads a data message under a key and the memory of that key: decrypted first, compared with the memory second. The
 * result is `accepted` with the frame, `dropped`, or `not opened` if the message cannot be decrypted. */
export const receive = (key, memory, message) => {
  const { value: read } = attempt(() => readData(key, message));
  if (read === undefined) return { result: "not opened" };
  return memory.accept(read.counter) ? { result: "accepted", frame: read.frame } : { result: "dropped" };
};

// ── the vectors ──────────────────────────────────────────────────────────────

const main = () => {
const addressOf = (privateId) => hex(sha256(Buffer.from(privateId, "utf8"))).slice(0, 32);

const initiator = {
  privateId: "aaaaaaaaaaaaaaaaaaaaaaaa1",
  staticPrivate: unhex("000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"),
  ephemeralPrivate: unhex("202122232425262728292a2b2c2d2e2f303132333435363738393a3b3c3d3e3f"),
};
const responder = {
  privateId: "bbbbbbbbbbbbbbbbbbbbbbbb2",
  staticPrivate: unhex("404142434445464748494a4b4c4d4e4f505152535455565758595a5b5c5d5e5f"),
  ephemeralPrivate: unhex("606162636465666768696a6b6c6d6e6f707172737475767778797a7b7c7d7e7f"),
};
for (const side of [initiator, responder]) {
  side.address = addressOf(side.privateId);
  side.staticPublic = publicOf(side.staticPrivate);
  side.ephemeralPublic = publicOf(side.ephemeralPrivate);
}

const prologue = PROLOGUE;
const first = initiate({
  prologue,
  staticPrivate: initiator.staticPrivate,
  ephemeralPrivate: initiator.ephemeralPrivate,
  responderStatic: responder.staticPublic,
});
const asResponder = { prologue, staticPrivate: responder.staticPrivate, ephemeralPrivate: responder.ephemeralPrivate };
const answered = respond({ ...asResponder, initiation: first.message });
const asInitiator = { state: first.state, staticPrivate: initiator.staticPrivate, ephemeralPrivate: initiator.ephemeralPrivate };
const done = finish({ ...asInitiator, response: answered.message });

// Self-checks: both sides hold the same keys and hash, the responder learned the initiator's key, and a changed
// byte anywhere is refused.
const check = (ok, what) => {
  if (!ok) throw new Error(`self-check failed: ${what}`);
};
/** Checks that a message cannot be decrypted when one bit of any byte after its type is changed. It is not the lowest
 * bit, because that would change the counter 2^64 - 2 to 2^64 - 1, which is refused without being decrypted. */
const checkChanges = (what, message, read) => {
  for (let at = 1; at < message.length; at++) {
    const changed = Buffer.from(message);
    changed[at] ^= 2;
    check(attempt(() => read(changed)).refusedBy === "authentication", `${what} was not refused by the authentication after byte ${at} was changed`);
  }
};
check(answered.toResponder.equals(done.toResponder) && answered.toInitiator.equals(done.toInitiator), "keys differ");
check(answered.hash.equals(done.hash), "handshake hashes differ");
check(answered.initiatorStatic.equals(initiator.staticPublic), "the responder read another static key");
check(!answered.toResponder.equals(answered.toInitiator), "one key for both directions");
checkChanges("the initiation", first.message, (initiation) => respond({ ...asResponder, initiation }));
checkChanges("the response", answered.message, (response) => finish({ ...asInitiator, response }));
check(finish({ ...asInitiator, response: answered.message }).hash.equals(done.hash), "a refused response changed the initiator's state");
// Another prologue must fail at the initiation.
check(
  attempt(() => respond({ ...asResponder, prologue: Buffer.from("portals-relay-e2ee/2", "ascii"), initiation: first.message })).refusedBy === "authentication",
  "an initiation under another prologue was accepted",
);
// An initiation to another static key must fail.
check(
  attempt(() => respond({ ...asResponder, staticPrivate: initiator.staticPrivate, initiation: first.message })).refusedBy === "authentication",
  "an initiation for another responder was accepted",
);

// A session sends no counter from 2^32 on, but a receiver accepts every counter up to 2^64 - 2. The file has all digits
// of each counter. JavaScript cannot represent most numbers above 2^53, so a test in JavaScript reads the counter from
// the message.
const portals = Buffer.from("portals", "utf8");
const frames = [
  { from: "initiator", counter: 0, frame: Buffer.from("a16474797065656e746572", "hex") },
  { from: "responder", counter: 0, frame: Buffer.from("a0", "hex") },
  { from: "initiator", counter: 7, frame: Buffer.alloc(0) },
  { from: "responder", counter: 4294967296, frame: portals, note: "a counter above 32 bits" },
  { from: "initiator", counter: 2n ** 53n, frame: portals, note: "the counter 2^53" },
  { from: "responder", counter: 2n ** 63n - 1n, frame: portals, note: "the counter 2^63 - 1" },
  { from: "initiator", counter: 2n ** 63n, frame: portals, note: "the counter 2^63" },
  { from: "responder", counter: 2n ** 64n - 2n, frame: portals, note: "the counter 2^64 - 2, the highest that is accepted" },
];
const data = frames.map(({ from, counter, frame, note }) => {
  const key = from === "initiator" ? done.toResponder : done.toInitiator;
  const message = dataMessage(key, counter, frame);
  const back = readData(key, message);
  check(back.frame.equals(frame) && back.counter === BigInt(counter), "a data message did not read back");
  checkChanges(`the data message with the counter ${counter}`, message, (changed) => readData(key, changed));
  const other = from === "initiator" ? done.toInitiator : done.toResponder;
  check(attempt(() => readData(other, message)).refusedBy === "authentication", "a data message was read with the other direction's key");
  return { from, counter: JSON.rawJSON(String(counter)), frame: hex(frame), message: hex(message), note };
});

// The main initiation with only its ephemeral key replaced. The authentication refuses it too, so it does not show
// whether the DH result is compared, and it names no check.
const zeroEphemeral = cat([INITIATION], Buffer.alloc(32), first.message.subarray(33));
check(attempt(() => respond({ ...asResponder, initiation: zeroEphemeral })).refusedBy === "zero", "the DH result of a zero ephemeral key was not refused");
check(attempt(() => respond({ ...asResponder, initiation: zeroEphemeral, without: "zero" })).refusedBy === "authentication", "the replaced ephemeral key was accepted");

// Handshake messages that one check refuses: initiations that the responder reads, and responses that the initiator
// reads after it has sent the main initiation. Every other part of them is right, so each is accepted when that check
// is switched off. Only the authentication cannot be switched off.
const written = {
  prologue,
  responderStatic: responder.staticPublic,
  ephemeralPublic: initiator.ephemeralPublic,
  es: dh(initiator.ephemeralPrivate, responder.staticPublic),
  staticWritten: initiator.staticPublic,
  ss: dh(initiator.staticPrivate, responder.staticPublic),
};
check(craftInitiation(written).message.equals(first.message), "a crafted initiation with unchanged values differs from the initiation");
// Both DH results are made with the responder's ephemeral key, so either both are zero or neither is.
const writtenResponse = {
  state: first.state,
  ephemeralPublic: responder.ephemeralPublic,
  ee: dh(responder.ephemeralPrivate, initiator.ephemeralPublic),
  se: dh(responder.ephemeralPrivate, initiator.staticPublic),
};
check(craftResponse(writtenResponse).equals(answered.message), "a crafted response with unchanged values differs from the response");
const topBitSet = (key) => cat(key.subarray(0, 31), [key[31] | 0x80]);
/** A handshake message that was changed after it was written: the top bit of its ephemeral key is set. */
const topBitChanged = (message) => cat(message.subarray(0, 1), topBitSet(message.subarray(1, 33)), message.subarray(33));
/** A message with the first byte of its last tag changed. */
const lastTagChanged = (message) => cat(message.subarray(0, -16), [message.at(-16) ^ 1], message.subarray(-15));
/** The key 2^255 - 256 + `lowest`. */
const near = (lowest) => cat([lowest], Buffer.alloc(30, 0xff), [0x7f]);
// With each of these public keys, every DH result is 32 zero bytes.
const zero = Buffer.alloc(32);
const one = cat([1], Buffer.alloc(31));
const ofOrder8 = unhex("e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800");
// The public key of this private key is 9, and 2^255 - 10 is a second writing of it.
const nine = unhex("a023cdd083ef5bb82f10d62e59e15a6800000000000000000000000000000050");
check(publicOf(nine).equals(cat([9], Buffer.alloc(31))), "the public key is not 9");

/** Checks that each message is refused by the check `name` and by no other, and returns the entries of the file. A case
 * has the values that differ from a right message, which `craft` writes, or the complete `message`. */
const refusedEntries = (what, craft, read, cases) =>
  cases.map(({ name, why, message, ...change }) => {
    message ??= craft(change);
    for (const without of [undefined, "size", "zero", "canonical", "own"]) {
      const { refusedBy } = attempt(() => read(message, without));
      const checks = without === undefined ? "with every check" : `without the check ${without}`;
      check(refusedBy === (without === name ? undefined : name), `${checks}, ${refusedBy ? `the check ${refusedBy} refused` : "nothing refused"} the ${what}: ${why}`);
    }
    return { message: hex(message), why, check: name };
  });

const refusedInitiations = refusedEntries(
  "initiation",
  (change) => craftInitiation({ ...written, ...change }).message,
  (initiation, without) => respond({ ...asResponder, initiation, without }),
  [
    { name: "zero", why: "the ephemeral key is 32 zero bytes, and so is the result of es", ephemeralPublic: zero, es: zero },
    { name: "zero", why: "the ephemeral key is 1, and the result of es is 32 zero bytes", ephemeralPublic: one, es: zero },
    { name: "zero", why: "the ephemeral key has order 8, and the result of es is 32 zero bytes", ephemeralPublic: ofOrder8, es: zero },
    { name: "canonical", why: "the static key is written with its top bit set", staticWritten: topBitSet(initiator.staticPublic) },
    { name: "canonical", why: "the static key 9 is written as 2^255 - 10", staticWritten: near(0xf6), ss: dh(nine, responder.staticPublic) },
    { name: "own", why: "the static key is the responder's own", staticWritten: responder.staticPublic, ss: dh(responder.staticPrivate, responder.staticPublic) },
    { name: "zero", why: "the static key has order 8, and the result of ss is 32 zero bytes", staticWritten: ofOrder8, ss: zero },
    { name: "authentication", why: "the top bit of the ephemeral key was set after the initiation was written", message: topBitChanged(first.message) },
    { name: "size", why: "it carries a payload of 1 byte, so it has 98 bytes", payload: Buffer.alloc(1) },
    { name: "authentication", why: "the first byte of the last tag is changed", message: lastTagChanged(first.message) },
    { name: "authentication", why: "the first byte of the tag over the static key was changed before it was hashed, so the last tag is right", staticTagChanged: true },
  ],
);
const early = () => {
  throw new Error("self-check failed: an ephemeral key was requested for a refused initiation");
};
for (const { message } of refusedInitiations) attempt(() => respond({ ...asResponder, ephemeral: early, initiation: unhex(message) }));

const refusedResponses = refusedEntries(
  "response",
  (change) => craftResponse({ ...writtenResponse, ...change }),
  (response, without) => finish({ ...asInitiator, response, without }),
  [
    { name: "zero", why: "the ephemeral key is 32 zero bytes, and so are the results of ee and se", ephemeralPublic: zero, ee: zero, se: zero },
    { name: "zero", why: "the ephemeral key is 1, and the results of ee and se are 32 zero bytes", ephemeralPublic: one, ee: zero, se: zero },
    { name: "zero", why: "the ephemeral key has order 8, and the results of ee and se are 32 zero bytes", ephemeralPublic: ofOrder8, ee: zero, se: zero },
    { name: "authentication", why: "the top bit of the ephemeral key was set after the response was written", message: topBitChanged(answered.message) },
    { name: "size", why: "it carries a payload of 1 byte, so it has 50 bytes", payload: Buffer.alloc(1) },
    { name: "authentication", why: "the first byte of the tag is changed", message: lastTagChanged(answered.message) },
  ],
);

// Handshake messages that are accepted. Only a static key must be canonical: an ephemeral key that is not canonical is
// hashed as it is written, and X25519 reads it as the canonical key that it is a second writing of.
const acceptedInitiations = [
  { initiatorStatic: publicOf(nine), note: "the static key 9, written canonically", staticWritten: publicOf(nine), ss: dh(nine, responder.staticPublic) },
  { initiatorStatic: initiator.staticPublic, note: "the ephemeral key is written with its top bit set", ephemeralPublic: topBitSet(initiator.ephemeralPublic) },
  { initiatorStatic: initiator.staticPublic, note: "the ephemeral key 9 is written as 2^255 - 10", ephemeralPublic: near(0xf6), es: dh(nine, responder.staticPublic) },
].map(({ initiatorStatic, note, ...change }) => {
  const { message } = craftInitiation({ ...written, ...change });
  check(attempt(() => respond({ ...asResponder, initiation: message })).value?.initiatorStatic.equals(initiatorStatic), `an initiation was refused: ${note}`);
  return { message: hex(message), initiatorStatic: hex(initiatorStatic), note };
});
const acceptedResponses = [
  { note: "the ephemeral key is written with its top bit set", ephemeralPublic: topBitSet(responder.ephemeralPublic) },
  { note: "the ephemeral key 9 is written as 2^255 - 10", ephemeralPublic: near(0xf6), ee: dh(nine, initiator.ephemeralPublic), se: dh(nine, initiator.staticPublic) },
].map(({ note, ...change }) => {
  const message = craftResponse({ ...writtenResponse, ...change });
  check(attempt(() => finish({ ...asInitiator, response: message })).value, `a response was refused: ${note}`);
  return { message: hex(message), note };
});

// Data messages that are refused. The first is encrypted correctly: only its counter refuses it. It and the second one
// are dropped without being decrypted, so a side sends nothing for them. The third one cannot be decrypted, so a side
// sends `04`.
const lastCounter = 2n ** 64n - 1n;
const lastMessage = dataMessage(done.toInitiator, lastCounter, portals);
check(decrypt(done.toInitiator, lastCounter, Buffer.alloc(0), lastMessage.subarray(9)).equals(portals), "the message with the counter 2^64 - 1 is not encrypted correctly");
const refusedData = [
  { from: "responder", message: hex(lastMessage), why: "the counter is 2^64 - 1" },
  { from: "initiator", message: data[0].message.slice(0, 48), why: "24 bytes" },
  { from: "initiator", message: hex(lastTagChanged(unhex(data[0].message))), why: "the first byte of the tag is changed", check: "authentication" },
];
for (const { from, message, why, check: name = "payload" } of refusedData) {
  check(attempt(() => readData(from === "initiator" ? done.toResponder : done.toInitiator, unhex(message))).refusedBy === name, `a data message was read: ${why}`);
}

// The receiver's memory: what happens to each data message, in the order of arrival. A message that cannot be decrypted
// has its last byte changed. Every message carries the same frame, so a counter that repeats is the same message again.
const memoryKey = unhex("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f");
const [accepted, dropped, notDecrypted] = ["accepted", "dropped", "not opened"];
const sequences = [
  {
    note: "repeats, the edges of the 63 remembered counters, a message that does not open, and counters above 32 bits",
    arrivals: [
      [0, accepted], [0, dropped], [5, accepted], [3, accepted], [3, dropped], [69, accepted], [5, dropped], [6, accepted],
      [6, dropped], [70, accepted], [6, dropped], [7, accepted], [1000, notDecrypted], [100, accepted], [37, accepted],
      [36, dropped], [2 ** 32, accepted], [2 ** 32 - 1, accepted], [2 ** 32 - 63, accepted], [2 ** 32 - 64, dropped],
      [100, dropped], [2 ** 53 - 1, accepted],
    ],
  },
  {
    note: "what is remembered after the highest counter grows by 1, 31, 32, 64, 63 and 100",
    arrivals: [
      [10, accepted], [9, accepted], [11, accepted], [11, dropped], [10, dropped], [42, accepted], [10, dropped],
      [74, accepted], [43, accepted], [42, dropped], [11, dropped], [138, accepted], [138, dropped], [106, accepted],
      [75, accepted], [201, accepted], [138, dropped], [301, accepted], [301, dropped], [265, accepted], [238, accepted],
      [237, dropped],
    ],
  },
  {
    note: "a message that does not open and has a counter below the highest, and distances of 2^32 and more",
    arrivals: [
      [7, accepted], [5, notDecrypted], [5, accepted], [5, dropped], [2 ** 32 + 7, accepted], [2 ** 32 + 5, accepted],
      [2 ** 32 + 7, dropped], [7, dropped], [6, dropped], [2n ** 64n - 2n, accepted], [7, dropped],
    ],
  },
  {
    note: "counters of 2^53 and above",
    arrivals: [
      [2n ** 53n, accepted], [2n ** 53n + 1n, accepted], [2n ** 53n, dropped], [2n ** 63n - 1n, accepted],
      [2n ** 63n, accepted], [2n ** 63n - 1n, dropped], [2n ** 63n, dropped], [2n ** 63n - 2n, accepted],
      [2n ** 64n - 2n, accepted], [2n ** 64n - 3n, accepted], [2n ** 64n - 2n, dropped], [2n ** 64n - 65n, accepted],
      [2n ** 64n - 66n, dropped],
    ],
  },
].map(({ note, arrivals }) => {
  const memory = createMemory();
  const steps = arrivals.map(([counter, expected]) => {
    const message = dataMessage(memoryKey, counter, portals);
    if (expected === notDecrypted) message[message.length - 1] ^= 1;
    const { result } = receive(memoryKey, memory, message);
    check(result === expected, `the data message with the counter ${counter} was ${result} and not ${expected}`);
    return { counter: JSON.rawJSON(String(counter)), result, message: hex(message) };
  });
  return { note, steps };
});

// Key texts: the one canonical writing is read, every other writing is refused.
const keyText = b64url(responder.staticPublic);
const acceptedKeyTexts = [
  { key: responder.staticPublic, note: "the responder's key" },
  { key: near(0xec), note: "2^255 - 20, the largest canonical key" },
  { key: cat([0xed, 0xfe], Buffer.alloc(29, 0xff), [0x7f]), note: "2^255 - 275: byte 31 is 7f and byte 0 is ed, but byte 1 is not ff" },
  { key: cat([0xed], Buffer.alloc(29, 0xff), [0xfe, 0x7f]), note: "2^255 - 2^240 - 19: byte 31 is 7f and byte 0 is ed, but byte 30 is not ff" },
  { key: zero, note: "0, the smallest key: it is canonical, although no handshake with it is possible" },
].map(({ key, note }) => {
  check(attempt(() => keyOfText(b64url(key))).value?.equals(key), `the key text did not read back: ${note}`);
  return { text: b64url(key), key: hex(key), note };
});
const spare = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const refusedKeyTexts = [
  { text: b64url(topBitSet(responder.staticPublic)), why: "the top bit of the key is set" },
  { text: keyText.slice(0, 42) + spare[spare.indexOf(keyText[42]) + 1], why: "the two spare bits of the last character are not zero" },
  { text: keyText.slice(0, 42), why: "42 characters" },
  { text: `${keyText}=`, why: "padding" },
  { text: keyText.replace(/[-_]/, "+").replace(/^(.)/, "+"), why: "a character outside base64url" },
  { text: b64url(near(0xed)), why: "2^255 - 19" },
  { text: b64url(near(0xf6)), why: "2^255 - 10" },
  { text: b64url(near(0xff)), why: "2^255 - 1" },
  { text: `${keyText}\n`, why: "a line end after the 43 characters" },
];
for (const { text, why } of refusedKeyTexts) check(attempt(() => keyOfText(text)).refusedBy, `a key text was read: ${why}`);

const fieldsOf = (side) => ({
  privateId: side.privateId,
  address: side.address,
  staticPrivate: hex(side.staticPrivate),
  staticPublic: hex(side.staticPublic),
  staticPublicInLink: b64url(side.staticPublic),
  ephemeralPrivate: hex(side.ephemeralPrivate),
  ephemeralPublic: hex(side.ephemeralPublic),
});

console.log(
  JSON.stringify(
    {
      name: NAME,
      // `webpoint` is the name of the Portals relay. A link to an address on it is webpoint:<address>.<public key>.
      link: `webpoint:${responder.address}.${b64url(responder.staticPublic)}`,
      prologue: hex(prologue),
      initiator: fieldsOf(initiator),
      responder: fieldsOf(responder),
      initiation: hex(first.message),
      response: hex(answered.message),
      handshakeHash: hex(done.hash),
      keys: { initiatorToResponder: hex(done.toResponder), responderToInitiator: hex(done.toInitiator) },
      data,
      refusedInitiations: [{ message: hex(zeroEphemeral), why: "the ephemeral key is 32 zero bytes", note: "names no check: the authentication refuses it too" }, ...refusedInitiations],
      refusedKeyTexts,
      acceptedKeyTexts,
      acceptedInitiations,
      refusedResponses,
      acceptedResponses,
      refusedData,
      memory: { key: hex(memoryKey), frame: hex(portals), sequences },
    },
    null,
    2,
  ),
);
};

// Links in the path are resolved, so that the script also runs through a linked folder.
if (process.argv[1] !== undefined && fs.existsSync(process.argv[1]) && fs.realpathSync(process.argv[1]) === import.meta.filename) main();

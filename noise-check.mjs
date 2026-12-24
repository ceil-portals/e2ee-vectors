// Copyright (c) 2026 ceil.dev
// SPDX-License-Identifier: MIT

// Checks the reference script's Noise functions against the published test vectors (the cacophony set).
// Run: node noise-check.mjs <path to cacophony.txt>
// The published file is read as data only. The functions under test are the ones `e2ee-ref.mjs` makes its vectors with.
import fs from "node:fs";
import { decrypt, encrypt, finish, initiate, respond } from "./e2ee-ref.mjs";

const NAME = "Noise_IK_25519_AESGCM_SHA256";
const unhex = (text) => Buffer.from(text, "hex");
const hex = (bytes) => Buffer.from(bytes).toString("hex");

const published = JSON.parse(fs.readFileSync(process.argv[2], "utf8"));
const vectors = (published.vectors ?? published).filter((one) => one.protocol_name === NAME);
if (vectors.length === 0) throw new Error(`no published vector named ${NAME}`);

let differ = 0;
const check = (what, mine, theirs) => {
  const same = mine === theirs;
  if (!same) differ++;
  console.log(`${same ? "ok  " : "DIFF"} ${what}`);
  if (!same) console.log(`  mine   ${mine}\n  theirs ${theirs}`);
};

for (const vector of vectors) {
  const prologue = unhex(vector.init_prologue);
  check("both sides use one prologue", vector.init_prologue, vector.resp_prologue);
  const [first, second, ...rest] = vector.messages;
  // Only these show that the handshake hash and the two keys are right. That both sides agree does not show it, because
  // the same functions compute both.
  if (vector.handshake_hash === undefined || rest.length === 0) throw new Error("the published vector must have a handshake hash and a message after the handshake");

  // -> e, es, s, ss
  const started = initiate({
    prologue,
    staticPrivate: unhex(vector.init_static),
    ephemeralPrivate: unhex(vector.init_ephemeral),
    responderStatic: unhex(vector.init_remote_static),
    payload: unhex(first.payload),
  });
  check("message 1 (initiation)", hex(started.message.subarray(1)), first.ciphertext);

  // <- e, ee, se, written from the published initiation
  const answered = respond({
    prologue,
    staticPrivate: unhex(vector.resp_static),
    ephemeralPrivate: unhex(vector.resp_ephemeral),
    initiation: Buffer.concat([Buffer.from([1]), unhex(first.ciphertext)]),
    payload: unhex(second.payload),
    without: "size",
  });
  check("message 1 payload as the responder reads it", hex(answered.read), first.payload);
  check("message 2 (response)", hex(answered.message.subarray(1)), second.ciphertext);

  const done = finish({
    state: started.state,
    staticPrivate: unhex(vector.init_static),
    ephemeralPrivate: unhex(vector.init_ephemeral),
    response: Buffer.concat([Buffer.from([2]), unhex(second.ciphertext)]),
    without: "size",
  });
  check("message 2 payload as the initiator reads it", hex(done.read), second.payload);
  check("handshake hash (initiator)", hex(done.hash), vector.handshake_hash);
  check("handshake hash (responder)", hex(answered.hash), vector.handshake_hash);
  check("both sides hold the same keys", hex(done.toResponder) + hex(done.toInitiator), hex(answered.toResponder) + hex(answered.toInitiator));

  // The messages after the handshake: the initiator writes the third, the responder the fourth, and so on. Each
  // direction counts from 0, and nothing is associated data.
  const counters = { initiator: 0, responder: 0 };
  rest.forEach((message, at) => {
    const from = at % 2 === 0 ? "initiator" : "responder";
    const key = from === "initiator" ? done.toResponder : done.toInitiator;
    const counter = counters[from]++;
    check(`message ${at + 3} (${from}, counter ${counter})`, hex(encrypt(key, counter, Buffer.alloc(0), unhex(message.payload))), message.ciphertext);
    check(`message ${at + 3} is decrypted`, hex(decrypt(key, counter, Buffer.alloc(0), unhex(message.ciphertext))), message.payload);
  });
}

console.log(differ === 0 ? `ALL MATCH (${vectors.length} published vector)` : `${differ} differ`);
process.exitCode = differ === 0 ? 0 : 1;

# Test vectors for the end-to-end encryption of Portals

Portals has an end-to-end encryption for an ether whose payloads pass through a relay. This repository holds the test vectors that every implementation of it reproduces, and the reference scripts that write them.

| Library | Package |
| --- | --- |
| [Portals in TypeScript](https://github.com/ceil-portals/portals-ts) | `@ceil-portals/e2ee` |
| [Portals in Rust](https://github.com/ceil-portals/portals-rust) | `portals-e2ee` |
| [Portals in Swift](https://github.com/ceil-portals/portals-swift) | `CeilPortalsE2EE` |

The handshake is `Noise_IK_25519_AESGCM_SHA256` of the [Noise Protocol Framework](https://noiseprotocol.org/noise.html), with the prologue `portals-relay-e2ee/1`. The README of each package describes its API.

## Files

| File | Content |
| --- | --- |
| `vectors.json` | Fixed keys for both sides, the two handshake messages, the handshake hash, the session keys and data messages. Key texts, handshake messages and data messages that must be accepted, and ones that must be refused, each with the check that refuses it. Sequences of counters for the receiver's memory, with the result of each message |
| `sessions.json` | Scenarios for the sessions. A step is one input to one side, with the time: a frame to send, or a payload that arrived. Each step lists the exact outputs of that side, in order |
| `e2ee-ref.mjs` | The reference script that writes `vectors.json` |
| `sessions-ref.mjs` | The reference script that writes `sessions.json` |
| `noise-check.mjs` | Checks the handshake functions of `e2ee-ref.mjs` against a published test vector of the Noise Protocol Framework |
| `swift-check.swift` | A second implementation of the key texts and the messages, with CryptoKit. It makes every message of `vectors.json` itself and compares the bytes |

The value `link` of `vectors.json` is a link to the responder's address on `webpoint`, the Portals relay: `webpoint:<address>.<public key>`.

The scripts are written for producing and checking test vectors, not for use in an application.

## Using the vectors

The tests of each library read this folder from the environment variable `E2EE_VECTORS`. If the variable is not set, they read a folder named `e2ee-vectors` next to the library's repository.

```sh
git clone https://github.com/ceil-portals/e2ee-vectors
E2EE_VECTORS="$PWD/e2ee-vectors" cargo test    # in portals-rust
```

An implementation must reproduce every value of `vectors.json`, and return the listed outputs for every step of every scenario in `sessions.json`. The current time and the ephemeral keys are parameters of the sessions, so a scenario needs no timer and no random value.

## Checking the files

The scripts need Node 22 or later, and no packages.

```sh
node e2ee-ref.mjs | cmp - vectors.json
node sessions-ref.mjs | cmp - sessions.json
```

Each command prints nothing if the script reproduces its file. To write a file again, redirect the output: `node e2ee-ref.mjs > vectors.json`.

`noise-check.mjs` reads the published test vectors of the Noise Protocol Framework, the file `cacophony.txt`, which is not part of this repository:

```sh
node noise-check.mjs /path/to/cacophony.txt
```

`swift-check.swift` runs on a Mac:

```sh
swiftc swift-check.swift -o swift-check && ./swift-check vectors.json
```

## Licence

MIT, see [LICENSE](LICENSE). Every script states this in its first two lines.

The licence does not grant the right to use the name CEIL Portals, a trademark of ceil.dev. [The paradigm's `TRADEMARK.md`](https://github.com/ceil-portals/portals-paradigm/blob/main/TRADEMARK.md) explains when a program may state that it complies with CEIL Portals.

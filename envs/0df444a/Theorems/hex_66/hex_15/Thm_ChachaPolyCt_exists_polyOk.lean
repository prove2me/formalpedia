-- Prove2me | Theorems.hex_66.hex_15.Thm_ChachaPolyCt_exists_polyOk
-- name    : ChachaPolyCt.exists_polyOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-13T15:35:17.148256+00:00
-- url     : https://prove2.me/theorems/66152bea-be25-5f93-9aee-181573fe95d0
-- title:
--   poly1305.h, CRYPTO_poly1305_init, _update and _finish — compute the Poly1305 tag in constant time
-- statement:
--   For every deterministic kernel `k` (`KernelOk`) there is a representation `PRep` of the 512-byte `poly1305_state` with `PolyOk (kernelProgram k) PRep` (bundle `ChachaPolyCt_Leaf`): `PRep q st key m` reads "the bytes `st` of the state at `q` hold the computation for the 32-byte key `key` after the message `m`". Three leaf contracts, with the pointers, the lengths and the length `mlen` of the message absorbed so far public:
--   - `CRYPTO_poly1305_init(state, key)`, the key disjoint from the state: the state represents the key and the empty message;
--   - `CRYPTO_poly1305_update(state, in, n)` of a state representing a message of length `mlen`, the input disjoint from the state: whatever key and message it represented, it represents the message followed by the input;
--   - `CRYPTO_poly1305_finish(state, mac)`, the 16-byte tag buffer disjoint from the state: writes RFC 8439's `poly1305_mac` of the message under the key (bundle `Poly1305Boringssl_Rfc8439`).
--
--   State, key and message may be secret; each run has its own key and message. The message length is public because the code branches on how many bytes it holds buffered.
--
--   Each call is entered as the executable's callers enter it (`CtCallOut`, bundle `ChachaPolyCt_Calls`): `sp` 16-byte aligned and the return address one of `returnSites`, the addresses after the instructions that call the function.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc (CRYPTO_poly1305_init, _update, _finish)

import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf

open ChachaPolyCt

theorem ChachaPolyCt.exists_polyOk :
    ∀ k, KernelOk k → ∃ PRep, PolyOk (kernelProgram k) PRep := by
  sorry

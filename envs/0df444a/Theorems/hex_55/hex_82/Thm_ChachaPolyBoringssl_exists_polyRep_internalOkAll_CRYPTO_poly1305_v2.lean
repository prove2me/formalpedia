-- Prove2me | Theorems.hex_55.hex_82.Thm_ChachaPolyBoringssl_exists_polyRep_internalOkAll_CRYPTO_poly1305_v2
-- name    : ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305_v2
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T15:23:10.134606+00:00
-- url     : https://prove2.me/theorems/55828e8c-ad68-5bd2-87fc-229eab3d61d7
-- title:
--   poly1305.h, CRYPTO_poly1305_init, _update, _finish — streaming Poly1305 computes the RFC 8439 tag
-- statement:
--   There is a representation `Rep : PolyRep`, relating the address $a$ of a `poly1305_state`, its 512 bytes, the 32-byte key and the message absorbed so far, such that the three functions meet their contracts under `internalOkAll` (bundle `ChachaPolyBoringssl_AeadSpecV2`; for every CPU, environment and hooks with `EnvOk`, at any address, each returns with its postcondition, the stack pointer and callee-saved registers restored and the frame untouched):
--   - `CRYPTO_poly1305_init(state, key)` (no stack frame): from 512 owned bytes at `state` and the 32-byte key at `key` (owned or read-only), it returns with state bytes $st'$ such that `Rep state st' key []`.
--   - `CRYPTO_poly1305_update(state, in, in_len)` (frame 4,192 bytes): from state bytes $st$ with `Rep state st key m` and `in_len` $= |inp|$ bytes $inp$ at `in` (owned or read-only), it returns with $st'$ such that `Rep state st' key (m ++ inp)`.
--   - `CRYPTO_poly1305_finish(state, mac)` (frame 4,176 bytes): from $st$ with `Rep state st key m` and 16 owned bytes at `mac`, it returns with `poly1305Mac m key` at `mac` (RFC 8439's Poly1305, bundle `Poly1305Boringssl_Rfc8439`) and some 512 bytes at `state`.
--
--   Any number of `update` calls with any lengths, zero included, may come between `init` and `finish`; the state is representable at every step. `Rep` may depend on the address: the code aligns the state inside the 512-byte buffer according to where it lies. Since `finish` writes the RFC tag, no representation satisfying the three contracts is degenerate.
--
--   **Formalization note.** The published Poly1305 mission on BoringSSL states these functions for a different build; this object's `init` and inner update differ, so its statements are restated here for `bsslAeadLib`, in the same shape.
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), include/openssl/poly1305.h and crypto/poly1305/poly1305.cc (CRYPTO_poly1305_init, _update, _finish)

import Definitions.hex_2e.hex_e4.Def_ChachaPolyBoringssl_AeadSpecV2

open ChachaPolyBoringssl ChachaPolyBoringsslV2

theorem ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305_v2 :
    ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => polyInitSpec 0 Rep) ∧
      internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep) ∧
      internalOkAll "CRYPTO_poly1305_finish" (fun _ _ => polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep) := by
  sorry

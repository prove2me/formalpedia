-- Prove2me | Theorems.hex_77.hex_2b.Thm_ChachaPolyBoringssl_internalOkAll_CRYPTO_poly1305_update_bsslPolyRep
-- name    : ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_update_bsslPolyRep
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-04T12:02:28.910491+00:00
-- url     : https://prove2.me/theorems/772bd03c-0966-5548-96fc-8d52efe5786d
-- title:
--   BoringSSL ChaCha20-Poly1305 (18d1ab4f) on AArch64 — CRYPTO_poly1305_update maintains the representation predicate bsslPolyRep
-- statement:
--   `internalOkAll "CRYPTO_poly1305_update" (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") bsslPolyRep)` states total correctness of `CRYPTO_poly1305_update(state, in, in_len)` in the AArch64 ChaCha20-Poly1305 library `ChachaPolyBoringssl.bsslAeadLib` (BoringSSL commit `18d1ab4f`). The contract is `ChachaPolyBoringssl.polyUpdateSpec` with its stack frame of 4192 bytes: the function's own 48 bytes and the block routine's 4144. It is instantiated at the representation predicate `ChachaPolyBoringssl.bsslPolyRep` of the bundle `ChachaPolyBoringssl_PolyRep`, and holds on every CPU and for every environment with `EnvOk`.
--
--   On entry, `x0 = state` owns 512 bytes $st$ with `bsslPolyRep state st key m`. `x1 = in` holds the bytes $inp$, owned or read-only, and `x2` $= |inp|$. The function returns with $inp$ unchanged and 512 bytes $st'$ at `state` such that `bsslPolyRep state st' key (m ++ inp)`.
--
--   With `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_init_bsslPolyRep` and `ChachaPolyBoringssl.internalOkAll_CRYPTO_poly1305_finish_bsslPolyRep` it gives `ChachaPolyBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305`.
-- source:
--   BoringSSL commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc lines 198-245 (CRYPTO_poly1305_update), compiled for AArch64 in the ChaCha20-Poly1305 library

import Definitions.hex_c1.hex_40.Def_ChachaPolyBoringssl_PolyRep

namespace ChachaPolyBoringssl

theorem internalOkAll_CRYPTO_poly1305_update_bsslPolyRep :
    internalOkAll "CRYPTO_poly1305_update"
      (fun _ _ => polyUpdateSpec (fr "CRYPTO_poly1305_update") bsslPolyRep) := by
  sorry

end ChachaPolyBoringssl

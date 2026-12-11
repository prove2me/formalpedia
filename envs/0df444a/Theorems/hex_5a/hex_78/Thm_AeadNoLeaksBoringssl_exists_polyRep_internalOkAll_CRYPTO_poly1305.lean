-- Prove2me | Theorems.hex_5a.hex_78.Thm_AeadNoLeaksBoringssl_exists_polyRep_internalOkAll_CRYPTO_poly1305
-- name    : AeadNoLeaksBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:55.207621+00:00
-- url     : https://prove2.me/theorems/5a78e5a9-ae55-5a67-b721-072131e97916
-- title:
--   poly1305.cc, CRYPTO_poly1305_init, update and finish — one state representation, trace unchanged
-- statement:
--   There is one representation `Rep` of the 512-byte `poly1305_state` for which `CRYPTO_poly1305_init`, `_update` and `_finish` meet `polyInitSpec 0 Rep`, `polyUpdateSpec` and `polyFinishSpec` (bundle `ChachaPolyBoringssl_AeadSpecV2`), each `internalOkAll` with no bound on addresses: init gives a state representing the key, update keeps it while reading the input, and finish consumes it and writes the Poly1305 tag of the bytes absorbed.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/poly1305/poly1305.cc: CRYPTO_poly1305_init, _update and _finish

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (PolyRep polyInitSpec polyUpdateSpec polyFinishSpec)

theorem AeadNoLeaksBoringssl.exists_polyRep_internalOkAll_CRYPTO_poly1305 :
    ∃ Rep : PolyRep,
      internalOkAll "CRYPTO_poly1305_init" (fun _ _ => (polyInitSpec 0 Rep).keepsTrace) ∧
      internalOkAll "CRYPTO_poly1305_update"
        (fun _ _ => (polyUpdateSpec (fr "CRYPTO_poly1305_update") Rep).keepsTrace) ∧
      internalOkAll "CRYPTO_poly1305_finish"
        (fun _ _ => (polyFinishSpec (fr "CRYPTO_poly1305_finish") Rep).keepsTrace) := by
  sorry

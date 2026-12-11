-- Prove2me | Theorems.hex_6a.hex_e6.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_hchacha20
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_hchacha20
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:55.927817+00:00
-- url     : https://prove2.me/theorems/6ae62b7e-79fc-5dde-90f9-87e9fdb6a98b
-- title:
--   chacha.cc, CRYPTO_hchacha20 — writes only its 32 output bytes, trace unchanged
-- statement:
--   `internalOkAll hchachaSym (fun _ _ => (hchachaSpec (fr "CRYPTO_hchacha20")).keepsTrace)` (bundle `ChachaPolyBoringssl_AeadSpecV2`), with no bound on addresses: `CRYPTO_hchacha20(out, key, nonce)` returns with HChaCha20 of the 32-byte key and 16-byte nonce in the 32 bytes at `out`.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha.cc: CRYPTO_hchacha20

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (hchachaSym hchachaSpec)

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_hchacha20 :
    internalOkAll hchachaSym (fun _ _ => (hchachaSpec (fr "CRYPTO_hchacha20")).keepsTrace) := by
  sorry

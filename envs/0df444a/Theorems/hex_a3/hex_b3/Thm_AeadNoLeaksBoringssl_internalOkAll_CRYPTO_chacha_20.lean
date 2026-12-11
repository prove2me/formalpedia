-- Prove2me | Theorems.hex_a3.hex_b3.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_chacha_20
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_chacha_20
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:56.025558+00:00
-- url     : https://prove2.me/theorems/a3b394e1-213c-5aa0-ad47-1c58a382c936
-- title:
--   chacha.cc, CRYPTO_chacha_20 — writes only the output, trace unchanged
-- statement:
--   `internalOkAll "CRYPTO_chacha_20" (fun _ _ => (chacha20Spec (fr "CRYPTO_chacha_20")).keepsTrace)` (bundle `ChachaPolyBoringssl_AeadSpecV2`), with no bound on addresses: `CRYPTO_chacha_20(out, in, in_len, key, nonce, ctr)` returns with `chacha20_encrypt(key, ctr, nonce, in)` at `out` (in place or separate), the key and nonce as on entry; the key may lie inside the data buffers and the nonce anywhere inside the input or output.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha.cc: CRYPTO_chacha_20

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (chacha20Spec)

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_chacha_20 :
    internalOkAll "CRYPTO_chacha_20" (fun _ _ => (chacha20Spec (fr "CRYPTO_chacha_20")).keepsTrace) := by
  sorry

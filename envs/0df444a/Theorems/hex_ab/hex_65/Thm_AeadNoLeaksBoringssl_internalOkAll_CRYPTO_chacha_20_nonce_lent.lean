-- Prove2me | Theorems.hex_ab.hex_65.Thm_AeadNoLeaksBoringssl_internalOkAll_CRYPTO_chacha_20_nonce_lent
-- name    : AeadNoLeaksBoringssl.internalOkAll_CRYPTO_chacha_20_nonce_lent
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:55.014729+00:00
-- url     : https://prove2.me/theorems/ab65c7cc-a4a1-54c0-a157-bd5179690c41
-- title:
--   chacha.cc, CRYPTO_chacha_20 — nonce in lent memory, writes only the output
-- statement:
--   `internalOkAll "CRYPTO_chacha_20" (fun _ _ => (chacha20LentSpec (fr "CRYPTO_chacha_20")).keepsTrace)` (bundle `AeadNoLeaksBoringssl_Leaves`), with no bound on addresses: `CRYPTO_chacha_20` with the key on its own and the 12-byte nonce inside the data buffers or inside two regions its caller lends, given back unchanged; the output bytes are unspecified. This is the shape the glue's second-input call needs.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha.cc: CRYPTO_chacha_20

import Definitions.hex_c4.hex_7c.Def_AeadNoLeaksBoringssl_Leaves

open AeadNoLeaksBoringssl

theorem AeadNoLeaksBoringssl.internalOkAll_CRYPTO_chacha_20_nonce_lent :
    internalOkAll "CRYPTO_chacha_20" (fun _ _ => (chacha20LentSpec (fr "CRYPTO_chacha_20")).keepsTrace) := by
  sorry

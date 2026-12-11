-- Prove2me | Theorems.hex_c5.hex_ec.Thm_AeadNoLeaksBoringssl_internalOkAll_ChaCha20_ctr32_neon
-- name    : AeadNoLeaksBoringssl.internalOkAll_ChaCha20_ctr32_neon
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-11T00:20:58.122478+00:00
-- url     : https://prove2.me/theorems/c5ecc395-fb58-5183-8abe-2860df2b7e7d
-- title:
--   chacha-armv8.pl, ChaCha20_ctr32_neon — writes only the output, trace unchanged
-- statement:
--   `internalOkAll "ChaCha20_ctr32_neon" (fun _ _ => (ctr32LentSpec (fr "ChaCha20_ctr32_neon") 1).keepsTrace)` (bundle `ChachaPolyBoringssl_Ctr32Lent`), with no bound on addresses: the NEON ChaCha20 block routine `ChaCha20_ctr32_neon(out, in, in_len, key, counter)` with `in_len` at least 1 returns with `chacha20_encrypt(key, ctr, nonce, in)` at `out`, the key and a region its caller lends given back unchanged.
--
--   `keepsTrace` (bundle `Libc_AllocLog`) adds one clause to the postcondition: the execution trace on return is the trace on entry, so the function makes no allocation. Otherwise the contract is the one of the ChaCha20-Poly1305 mission, under this mission's environment condition `EnvOk` (bundle `AeadNoLeaksBoringssl_Spec`).
-- source:
--   BoringSSL at commit 18d1ab4f10edab007a1d297deadef93d38e659b8 (https://boringssl.googlesource.com/boringssl/+/18d1ab4f10edab007a1d297deadef93d38e659b8), crypto/chacha/chacha-armv8.pl: ChaCha20_ctr32_neon

import Definitions.hex_46.hex_11.Def_AeadNoLeaksBoringssl_Spec
import Definitions.hex_05.hex_06.Def_ChachaPolyBoringssl_Ctr32Lent

open AeadNoLeaksBoringssl
open ChachaPolyBoringsslV2 (ctr32LentSpec)

theorem AeadNoLeaksBoringssl.internalOkAll_ChaCha20_ctr32_neon :
    internalOkAll "ChaCha20_ctr32_neon"
      (fun _ _ => (ctr32LentSpec (fr "ChaCha20_ctr32_neon") 1).keepsTrace) := by
  sorry

-- Prove2me | Theorems.hex_89.hex_1b.Thm_AesGcmDebianAll_gcm_decrypt_ctr32_ok
-- name    : AesGcmDebianAll.gcm_decrypt_ctr32_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:56.853026+00:00
-- url     : https://prove2.me/theorems/891bffdb-d618-5f7e-8d70-60d6baec5e80
-- title:
--   CRYPTO_gcm128_decrypt_ctr32 decrypts with a counter-mode routine, for every configuration
-- statement:
--   `CRYPTO_gcm128_decrypt_ctr32(ctx, in, out, len, stream)` meets `gcmCryptSpec false true 1888 gcmRepAll`: the contract of decryption with a 1888-byte stack frame, for `stream` a counter-mode routine the CPU runs for the context's AES implementation (`CtrFnOk`). `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_decrypt_ctr32 of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_decrypt_ctr32_ok :
    publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptSpec false true 1888 gcmRepAll) := by
  sorry

end AesGcmDebianAll

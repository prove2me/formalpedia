-- Prove2me | Theorems.hex_65.hex_03.Thm_AesGcmDebian_gcm_decrypt_ctr32_ok
-- name    : AesGcmDebian.gcm_decrypt_ctr32_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:39.199743+00:00
-- url     : https://prove2.me/theorems/65034cc4-98c9-54ba-985d-942682e32452
-- title:
--   CRYPTO_gcm128_decrypt_ctr32 decrypts with a counter-mode routine
-- statement:
--   `CRYPTO_gcm128_decrypt_ctr32(ctx, in, out, len, stream)` meets `gcmCryptSpec false true 304 gcmRep`: the contract of decryption with a 304-byte stack frame, for `stream` the address of `aes_v8_ctr32_encrypt_blocks` or of `aes_v8_ctr32_encrypt_blocks_unroll12_eor3`. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function CRYPTO_gcm128_decrypt_ctr32 of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_decrypt_ctr32_ok :
    publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptSpec false true 304 gcmRep) := by
  sorry

end AesGcmDebian

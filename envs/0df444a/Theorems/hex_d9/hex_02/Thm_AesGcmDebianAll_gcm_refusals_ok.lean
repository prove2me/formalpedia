-- Prove2me | Theorems.hex_d9.hex_02.Thm_AesGcmDebianAll_gcm_refusals_ok
-- name    : AesGcmDebianAll.gcm_refusals_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T04:06:57.810153+00:00
-- url     : https://prove2.me/theorems/d902ce63-d5a3-5346-93d6-d5122e5f104b
-- title:
--   The CRYPTO_gcm128 calls refuse late or overlong input without changing the context, for every configuration
-- statement:
--   On contexts represented by `gcmRepAll`: `CRYPTO_gcm128_aad` returns $-2$ when message bytes have been absorbed (`gcmAadLateSpec`) and $-1$ when the AAD would exceed $2^{61}$ bytes (`gcmAadLongSpec`); `CRYPTO_gcm128_encrypt`, `_decrypt`, `_encrypt_ctr32` and `_decrypt_ctr32` return $-1$ when the message would exceed $2^{36} - 32$ bytes (`gcmCryptLongSpec`, with stack frames 256, 224, 1888 and 1888 bytes). Each leaves the 448 context bytes unchanged. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmAllLib`, and for every CPU, every placement and hook table with `EnvOk`, the placed function meets the contract on the semantics with CPU features (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's read-only data lent to the call (bundle `AesGcmDebianAll_Spec`). The context representation is `gcmRepAll` (bundle `AesGcmDebianAll_GcmRep`), over every configuration `cfg` (AES implementation and GHASH implementation).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function the error returns of CRYPTO_gcm128_aad and the encryption and decryption calls of the compiled object libcrypto-lib-gcm128.o (Debian OpenSSL 3.5.9, arm64)

import Definitions.hex_19.hex_05.Def_AesGcmDebianAll_GcmRep

namespace AesGcmDebianAll

theorem gcm_refusals_ok :
    publicOk "CRYPTO_gcm128_aad" (gcmAadLateSpec 64 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_aad" (gcmAadLongSpec 64 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_encrypt" (gcmCryptLongSpec 256 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptLongSpec 224 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptLongSpec 1888 gcmRepAll) ∧
    publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptLongSpec 1888 gcmRepAll) := by
  sorry

end AesGcmDebianAll

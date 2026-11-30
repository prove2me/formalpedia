-- Prove2me | Theorems.hex_cd.hex_81.Thm_AesGcmDebian_gcm_refusals_ok
-- name    : AesGcmDebian.gcm_refusals_ok
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T21:13:42.589694+00:00
-- url     : https://prove2.me/theorems/cd81b31f-4229-5ca4-8095-997bca6427bc
-- title:
--   The CRYPTO_gcm128 calls refuse late or overlong input without changing the context
-- statement:
--   On contexts represented by `gcmRep`: `CRYPTO_gcm128_aad` returns $-2$ when message bytes have been absorbed (`gcmAadLateSpec`) and $-1$ when the AAD would exceed $2^{61}$ bytes (`gcmAadLongSpec`); `CRYPTO_gcm128_encrypt`, `_decrypt`, `_encrypt_ctr32` and `_decrypt_ctr32` return $-1$ when the message would exceed $2^{36} - 32$ bytes (`gcmCryptLongSpec`, with stack frames 176, 144, 304 and 304 bytes). Each leaves the 448 context bytes unchanged. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call (bundle `AesGcmDebian_Spec`). The context representation is `gcmRep` (bundle `AesGcmDebian_GcmRep`).
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function the error returns of CRYPTO_gcm128_aad and the encryption and decryption calls of the compiled object libcrypto-lib-gcm128.o

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep

namespace AesGcmDebian

theorem gcm_refusals_ok :
    publicOk "CRYPTO_gcm128_aad" (gcmAadLateSpec gcmRep) ∧
    publicOk "CRYPTO_gcm128_aad" (gcmAadLongSpec gcmRep) ∧
    publicOk "CRYPTO_gcm128_encrypt" (gcmCryptLongSpec 176 gcmRep) ∧
    publicOk "CRYPTO_gcm128_decrypt" (gcmCryptLongSpec 144 gcmRep) ∧
    publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptLongSpec 304 gcmRep) ∧
    publicOk "CRYPTO_gcm128_decrypt_ctr32" (gcmCryptLongSpec 304 gcmRep) := by
  sorry

end AesGcmDebian

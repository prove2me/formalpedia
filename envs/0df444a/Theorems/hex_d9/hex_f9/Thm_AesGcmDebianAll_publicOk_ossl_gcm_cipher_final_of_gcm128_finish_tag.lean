-- Prove2me | Theorems.hex_d9.hex_f9.Thm_AesGcmDebianAll_publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag
-- name    : AesGcmDebianAll.publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T01:41:21.245215+00:00
-- url     : https://prove2.me/theorems/d9f93344-3987-55f6-a411-ca250bbe2a85
-- title:
--   If CRYPTO_gcm128_finish and CRYPTO_gcm128_tag meet their contracts for a representation Rep, so does ossl_gcm_cipher_final, on every CPU
-- statement:
--   For every representation `Rep` of `GCM128_CONTEXT`: if `CRYPTO_gcm128_finish` meets `gcmFinishSpec 4176 Rep` and `CRYPTO_gcm128_tag` meets `gcmTagSpec 4224 Rep`, then `ossl_gcm_cipher_final(ctx, tag)` meets `provFinalSpec 4256 (provRepOf Rep)`: on a CPU reporting FP and Advanced SIMD, from a context whose engine represents $\langle key, \mathrm{some}\ iv, A, ct\rangle$ and a nonzero `tag` owning 16 bytes when the `enc` bit is set, else `taglen` $\le 16$ bytes $t$ (4256-byte stack frame), it leaves the engine representing the keyed state of $key$ and, with $T$ the tag block of $A$ and the ciphertext: when encrypting returns 1 and writes the 16 bytes of $T$ at `tag` and sets `taglen` to 16; when decrypting returns 1 if $t$ is the first `taglen` bytes of $T$ and 0 otherwise, leaving $t$ and the parameters unchanged. `publicOk` and `provRepOf` are as in `AesGcmDebianAll.publicOk_ossl_gcm_setiv_of_gcm128_setiv`. A step of the goal `AesGcmDebianAll.allCpuOk`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_cipher_final of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag (Rep : GcmRep)
    (hfin : publicOk "CRYPTO_gcm128_finish" (gcmFinishSpec 4176 Rep))
    (htag : publicOk "CRYPTO_gcm128_tag" (gcmTagSpec 4224 Rep)) :
    publicOk "ossl_gcm_cipher_final" (provFinalSpec 4256 (provRepOf Rep)) := by
  sorry

end AesGcmDebianAll

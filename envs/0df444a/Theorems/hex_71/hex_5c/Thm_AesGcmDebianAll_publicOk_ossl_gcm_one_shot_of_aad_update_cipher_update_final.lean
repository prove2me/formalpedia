-- Prove2me | Theorems.hex_71.hex_5c.Thm_AesGcmDebianAll_publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final
-- name    : AesGcmDebianAll.publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T01:41:21.562157+00:00
-- url     : https://prove2.me/theorems/715c8015-0137-5441-8cfd-0ca1d8bc6483
-- title:
--   If the provider's aad_update, cipher_update and cipher_final meet their contracts for a representation Rep, so does ossl_gcm_one_shot, on every CPU
-- statement:
--   For every representation `Rep`: if `ossl_gcm_aad_update` meets `provAadSpec 80 (provRepOf Rep)`, the local `generic_aes_gcm_cipher_update` meets `provUpdateSpec 1952 (provRepOf Rep)` and `ossl_gcm_cipher_final` meets `provFinalSpec 4256 (provRepOf Rep)`, then `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` meets `provOneShotSpec 4320 (provRepOf Rep)`: on a CPU reporting FP and Advanced SIMD, with the provider table `armv8_aes_gcm` or `aes_gcm` in the context's `hw` field, the engine representing $\langle key, \mathrm{some}\ iv, A, \mathrm{none}\rangle$, $|A| + |a| \le 2^{61}$, an input not crossing address $2^{63}$ read as signed, $in\_len \le 2^{36} - 32$ and a nonzero `tag` owning 16 bytes, it writes the key stream $\mathrm{GCTR}_K(\mathrm{inc}_{32}(J_0), x)$ XORed with the input at `out`, sets `taglen` to 16, leaves the engine representing the keyed state of $key$, and with $T$ the tag block: when encrypting returns 1 and writes $T$ at `tag`; when decrypting returns 1 if $t = T$ and 0 otherwise (4320-byte stack frame). `publicOk`, `internalOk` and `provRepOf` are as in `AesGcmDebianAll.publicOk_ossl_gcm_setiv_of_gcm128_setiv` (`internalOk` for a local, non-exported symbol). A step of the goal `AesGcmDebianAll.allCpuOk`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_one_shot of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final (Rep : GcmRep)
    (haad : publicOk "ossl_gcm_aad_update" (provAadSpec 80 (provRepOf Rep)))
    (hupd : internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpec 1952 (provRepOf Rep)))
    (hfin : publicOk "ossl_gcm_cipher_final" (provFinalSpec 4256 (provRepOf Rep))) :
    publicOk "ossl_gcm_one_shot" (provOneShotSpec 4320 (provRepOf Rep)) := by
  sorry

end AesGcmDebianAll

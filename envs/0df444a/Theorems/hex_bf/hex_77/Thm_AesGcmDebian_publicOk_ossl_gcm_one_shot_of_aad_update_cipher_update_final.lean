-- Prove2me | Theorems.hex_bf.hex_77.Thm_AesGcmDebian_publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final
-- name    : AesGcmDebian.publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T22:47:42.859889+00:00
-- url     : https://prove2.me/theorems/bf77ac18-4958-4bb7-a1dc-a7c08abe38c2
-- title:
--   If the provider's aad_update, cipher_update and cipher_final meet their contracts, so does ossl_gcm_one_shot
-- statement:
--   For every representation `Rep`: if `ossl_gcm_aad_update` meets `provAadSpec (provRepOf Rep)`, the local `generic_aes_gcm_cipher_update` meets `provUpdateSpec (provRepOf Rep)` and `ossl_gcm_cipher_final` meets `provFinalSpec (provRepOf Rep)`, then `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` meets `provOneShotSpec (provRepOf Rep)`: it seals or opens a whole message in one call per SP 800-38D. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call; `internalOk` is the same for a local (non-exported) symbol (bundle `AesGcmDebian_Spec`). `provRepOf Rep` represents the provider's engine bytes by the `GCM128_CONTEXT` representation `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696. This is a step of the goal `AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v2`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_one_shot of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final (Rep : GcmRep)
    (haad : publicOk "ossl_gcm_aad_update" (provAadSpec (provRepOf Rep)))
    (hupd : internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpec (provRepOf Rep)))
    (hfin : publicOk "ossl_gcm_cipher_final" (provFinalSpec (provRepOf Rep))) :
    publicOk "ossl_gcm_one_shot" (provOneShotSpec (provRepOf Rep)) := by
  sorry

end AesGcmDebian

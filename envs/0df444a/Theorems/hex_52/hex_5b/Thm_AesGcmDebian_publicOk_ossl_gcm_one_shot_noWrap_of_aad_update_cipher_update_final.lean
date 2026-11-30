-- Prove2me | Theorems.hex_52.hex_5b.Thm_AesGcmDebian_publicOk_ossl_gcm_one_shot_noWrap_of_aad_update_cipher_update_final
-- name    : AesGcmDebian.publicOk_ossl_gcm_one_shot_noWrap_of_aad_update_cipher_update_final
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-29T13:10:28.499281+00:00
-- url     : https://prove2.me/theorems/525b7774-216f-5caa-9cb9-ad0652b03a95
-- title:
--   If the provider's aad_update, cipher_update (input not crossing 2^63) and cipher_final meet their contracts, so does ossl_gcm_one_shot (input not crossing 2^63)
-- statement:
--   For every representation `Rep`: if `ossl_gcm_aad_update` meets `provAadSpec (provRepOf Rep)`, the local `generic_aes_gcm_cipher_update` meets `provUpdateSpecNoWrap (provRepOf Rep)` and `ossl_gcm_cipher_final` meets `provFinalSpec (provRepOf Rep)`, then `ossl_gcm_one_shot(ctx, aad, aad_len, in, in_len, out, tag, tag_len)` meets `provOneShotSpecNoWrap (provRepOf Rep)`: it seals or opens a whole message in one call per SP 800-38D. The two `NoWrap` contracts are `provUpdateSpec` and `provOneShotSpec` with the added precondition `NoSignedWrap` on the input pointer (`x1` for the update, `x3` for the one-shot call): the input's start, read as a signed 64-bit integer, plus its length is at most $2^{63}$ (bundle `AesGcmDebian_InputNoWrap`); the postconditions are unchanged. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call; `internalOk` is the same for a local (non-exported) symbol (bundle `AesGcmDebian_Spec`). `provRepOf Rep` represents the provider's engine bytes by the `GCM128_CONTEXT` representation `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696. This is a step of the goal `AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v3`; it replaces `AesGcmDebian.publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final` there.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_one_shot of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap

namespace AesGcmDebian

theorem publicOk_ossl_gcm_one_shot_noWrap_of_aad_update_cipher_update_final (Rep : GcmRep)
    (haad : publicOk "ossl_gcm_aad_update" (provAadSpec (provRepOf Rep)))
    (hupd : internalOk "generic_aes_gcm_cipher_update [libdefault_lib_cipher_aes_gcm_hw]"
      (provUpdateSpecNoWrap (provRepOf Rep)))
    (hfin : publicOk "ossl_gcm_cipher_final" (provFinalSpec (provRepOf Rep))) :
    publicOk "ossl_gcm_one_shot" (provOneShotSpecNoWrap (provRepOf Rep)) := by
  sorry

end AesGcmDebian

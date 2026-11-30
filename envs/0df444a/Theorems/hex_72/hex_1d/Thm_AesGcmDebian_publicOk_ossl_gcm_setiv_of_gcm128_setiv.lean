-- Prove2me | Theorems.hex_72.hex_1d.Thm_AesGcmDebian_publicOk_ossl_gcm_setiv_of_gcm128_setiv
-- name    : AesGcmDebian.publicOk_ossl_gcm_setiv_of_gcm128_setiv
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T22:36:22.556393+00:00
-- url     : https://prove2.me/theorems/721dcd21-b610-5343-ab6d-4afe9b1d7f80
-- title:
--   If CRYPTO_gcm128_setiv meets its contract, so does ossl_gcm_setiv
-- statement:
--   For every representation `Rep` of `GCM128_CONTEXT`: if `CRYPTO_gcm128_setiv` meets `gcmSetivSpec Rep`, then `ossl_gcm_setiv(ctx, iv, ivlen)` meets `provSetivSpec (provRepOf Rep)`: from an engine representing any state, $ivlen$ IV bytes with $8\,ivlen < 2^{64}$ and a 96-byte stack frame, it returns $1$ with the engine representing the same key, the IV, empty AAD and no ciphertext. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call; `internalOk` is the same for a local (non-exported) symbol (bundle `AesGcmDebian_Spec`). `provRepOf Rep` represents the provider's engine bytes by the `GCM128_CONTEXT` representation `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696. This is a step of the goal `AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v2`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_gcm_setiv of the compiled object libcommon-lib-ciphercommon_gcm_hw.o

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_ossl_gcm_setiv_of_gcm128_setiv (Rep : GcmRep)
    (hsetiv : publicOk "CRYPTO_gcm128_setiv" (gcmSetivSpec Rep)) :
    publicOk "ossl_gcm_setiv" (provSetivSpec (provRepOf Rep)) := by
  sorry

end AesGcmDebian

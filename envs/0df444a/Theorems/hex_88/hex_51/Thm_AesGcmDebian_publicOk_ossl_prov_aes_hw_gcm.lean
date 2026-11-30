-- Prove2me | Theorems.hex_88.hex_51.Thm_AesGcmDebian_publicOk_ossl_prov_aes_hw_gcm
-- name    : AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T22:36:21.484449+00:00
-- url     : https://prove2.me/theorems/8851994f-f20c-57ba-8a31-3f522b9a38cc
-- title:
--   ossl_prov_aes_hw_gcm selects the ARMv8 GCM table exactly when AES and PMULL are present
-- statement:
--   `ossl_prov_aes_hw_gcm(keybits)` of Debian's AArch64 `libdefault-lib-cipher_aes_gcm_hw.o` meets `hwGcmSpec`: with the capability word `cap` readable, it returns the address of the table `armv8_aes_gcm` when bits 2 (`ARMV8_AES`) and 5 (`ARMV8_PMULL`) of `cap` are set, and otherwise that of the generic table `aes_gcm` 48 bytes further, using no stack. `publicOk` means: the name is an exported symbol of `opensslDebianAesGcmLib`, and for every placement and hook table with `EnvOk`, the placed function meets the contract (total correctness, callee-saved registers and stack pointer restored, only the contract's footprint touched), with the library's data objects lent to the call; `internalOk` is the same for a local (non-exported) symbol (bundle `AesGcmDebian_Spec`). `provRepOf Rep` represents the provider's engine bytes by the `GCM128_CONTEXT` representation `Rep` at offset 248, the AES key schedule of the key at offset 704 and a counter-mode routine pointer at offset 696. This is a step of the goal `AesGcmDebian.publicOk_ossl_prov_aes_hw_gcm_and_exists_provOk_v2`.
-- source:
--   Debian OpenSSL 3.5.9-1~deb13u1 (arm64), libssl-dev_3.5.9-1~deb13u1_arm64.deb (https://deb.debian.org/debian/pool/main/o/openssl/libssl-dev_3.5.9-1~deb13u1_arm64.deb), libcrypto.a, function ossl_prov_aes_hw_gcm of the compiled object libdefault-lib-cipher_aes_gcm_hw.o

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_ossl_prov_aes_hw_gcm :
    publicOk "ossl_prov_aes_hw_gcm" hwGcmSpec := by
  sorry

end AesGcmDebian

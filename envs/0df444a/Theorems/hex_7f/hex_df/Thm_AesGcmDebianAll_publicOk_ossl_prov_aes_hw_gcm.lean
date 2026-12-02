-- Prove2me | Theorems.hex_7f.hex_df.Thm_AesGcmDebianAll_publicOk_ossl_prov_aes_hw_gcm
-- name    : AesGcmDebianAll.publicOk_ossl_prov_aes_hw_gcm
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:25:53.33891+00:00
-- url     : https://prove2.me/theorems/7fdfbe39-2a6e-5c4d-b266-94a390f78374
-- title:
--   cipher_aes_gcm_hw_armv8.inc, ossl_prov_aes_hw_gcm — returns the table armv8_aes_gcm when the capability word has AES and PMULL, and the table aes_gcm otherwise
-- statement:
--   Total correctness of the exported function `ossl_prov_aes_hw_gcm(keybits)` in Debian's AArch64 object code of OpenSSL's `cipher_aes_gcm_hw_armv8.inc`, under the contract `hwGcmSpec`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $cap$.
--   - **Before:** the capability word $cap$ readable at `OPENSSL_armcap_P` (`capRes`). No stack.
--   - **After:** `x0` is the address of the table `armv8_aes_gcm` (`tableAddr pl`, the start of the object's `.data.rel.ro`) when bits 2 (`ARMV8_AES`) and 5 (`ARMV8_PMULL`) of $cap$ are set, and of the table `aes_gcm` (48 bytes further) otherwise; $cap$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc lines 96–108 (the table armv8_aes_gcm and ossl_prov_aes_hw_gcm) and cipher_aes_gcm_hw.c lines 126–133 (the table aes_gcm)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_ossl_prov_aes_hw_gcm :
    publicOk "ossl_prov_aes_hw_gcm" hwGcmSpec := by
  sorry

end AesGcmDebianAll

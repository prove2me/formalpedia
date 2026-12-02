-- Prove2me | Theorems.hex_cc.hex_ff.Thm_AesGcmDebianAll_publicOk_armv8_aes_gcm_encrypt_decrypt
-- name    : AesGcmDebianAll.publicOk_armv8_aes_gcm_encrypt_decrypt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:23:16.452357+00:00
-- url     : https://prove2.me/theorems/ccffc4f8-bcca-5223-95a7-6d63aa78f77e
-- title:
--   cipher_aes_gcm_hw_armv8.inc, armv8_aes_gcm_encrypt and _decrypt — process the whole blocks of the input with the kernel the capability word selects and return their byte count
-- statement:
--   Total correctness of the exported C functions `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt(in, out, len, key, ivec, Xi)` (`x0`–`x5`) in Debian's AArch64 object code of OpenSSL's `cipher_aes_gcm_hw_armv8.inc`, under the contracts `armv8GcmSpec 144 true` and `armv8GcmSpec 144 false`, each `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at each function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $(g, cap)$, $g = (io, roK, roH, key, ks, x, o, xi, H, ivb)$ with `BulkOk 0 g`.
--   - **Before:** the CPU reports FP, Advanced SIMD, AES and PMULL; an `AES_KEY` with `KeySchedOk key ks` at `key`, for any AES key (16, 24 or 32 bytes); the input $x$ at `in` with $|x| = 16\lfloor len/16 \rfloor$ and `NoSignedWrap in |x|`, $|x| \le 2^{36}$, and as many bytes $o$ at `out`, in place or in separate buffers; the 16-byte accumulator $xi$ at `Xi`, `htable H` at `Xi + 32`, the counter block $ivb$ at `ivec`; the capability word $cap$ readable at `OPENSSL_armcap_P` (`capRes`), claiming only features the CPU has (`CapSound cpu cap`); a 144-byte stack frame.
--   - **After:** `x0` $= |x|$; $y = \mathrm{GCTR}_K(ivb, x)$ at `out`; at `Xi` GHASH continued over the ciphertext ($y$ for `_encrypt`, $x$ for `_decrypt`); at `ivec` the block advanced by $|x|/16$ increments; everything else handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc lines 15–76 (armv8_aes_gcm_encrypt, armv8_aes_gcm_decrypt)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_armv8_aes_gcm_encrypt_decrypt :
    publicOk "armv8_aes_gcm_encrypt" (armv8GcmSpec 144 true) ∧
    publicOk "armv8_aes_gcm_decrypt" (armv8GcmSpec 144 false) := by
  sorry

end AesGcmDebianAll

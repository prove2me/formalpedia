-- Prove2me | Theorems.hex_52.hex_bb.Thm_AesGcmDebianAll_internalOk_armv8_aes_gcm_initkey_of_gcmOk
-- name    : AesGcmDebianAll.internalOk_armv8_aes_gcm_initkey_of_gcmOk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:24:19.443426+00:00
-- url     : https://prove2.me/theorems/52bbc661-2497-5b52-81a7-519e9e38e0ba
-- title:
--   cipher_aes_gcm_hw_armv8.inc, armv8_aes_gcm_initkey — keys the engine with the given AES key, for every representation meeting the gcm128 contracts
-- statement:
--   For every representation `Rep : GcmRep` with `GcmOk Rep` (the `gcm128` milestone), total correctness of the provider's `static` function `armv8_aes_gcm_initkey(ctx, key, keylen)` (`x0`–`x2`), the first entry of the table `armv8_aes_gcm`, in Debian's AArch64 object code of OpenSSL's `cipher_aes_gcm_hw_armv8.inc`, under the contract `provInitkeySpec ReqAes 4176 (provRepOf Rep)`, `internalOk` (bundle `AesGcmDebianAll_Spec`): the function is a symbol of the code block, and on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at its address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $(pm, eb, ro, key, cap)$.
--   - **Before:** the CPU reports FP, Advanced SIMD and AES (`ReqAes`); the 88 parameter bytes $pm$ and the 712 engine bytes $eb$ of the context owned; the `keylen` bytes $key$ at a nonzero `key` (owned or read-only), `keylen` 16, 24 or 32; `ctx + 704` nonzero; the capability word $cap$ readable, with `CapSound cpu cap`; a 4176-byte stack frame.
--   - **After:** `w0` $= 1$; `key_set` (bit 2 of byte 84) set in the parameters (`setKeySet pm`); the engine representing `GcmAbs.keyed key` under `provRepOf Rep`; the key and the capability word handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), providers/implementations/ciphers/cipher_aes_gcm_hw_armv8.inc lines 78–93 (armv8_aes_gcm_initkey)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem internalOk_armv8_aes_gcm_initkey_of_gcmOk (Rep : GcmRep) (h : GcmOk Rep) :
    internalOk "armv8_aes_gcm_initkey [libdefault_lib_cipher_aes_gcm_hw]"
      (provInitkeySpec ReqAes 4176 (provRepOf Rep)) := by
  sorry

end AesGcmDebianAll

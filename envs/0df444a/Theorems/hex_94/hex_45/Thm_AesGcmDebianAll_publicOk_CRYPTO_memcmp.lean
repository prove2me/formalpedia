-- Prove2me | Theorems.hex_94.hex_45.Thm_AesGcmDebianAll_publicOk_CRYPTO_memcmp
-- name    : AesGcmDebianAll.publicOk_CRYPTO_memcmp
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:22:44.480162+00:00
-- url     : https://prove2.me/theorems/9445305e-626c-5765-8a1d-0306ee103c6b
-- title:
--   arm64cpuid.pl, CRYPTO_memcmp — returns zero exactly when the two byte strings agree
-- statement:
--   Total correctness of the exported function `CRYPTO_memcmp(a, b, len)` (`x0`–`x2`) in Debian's AArch64 object code of OpenSSL's `arm64cpuid.pl`, for each choice of `roA` and `roB`, under the contract `bcmpSpecRO roA roB`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU, every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. Ghost $(a, b, bs, cs)$.
--   - **Before:** the `len` bytes $bs$ at `a` (owned, or read-only when `roA`) and as many bytes $cs$ at `b` (owned, or read-only when `roB`); 4096 bytes of stack below the entry stack pointer.
--   - **After:** `w0` is zero exactly when $bs = cs$; both buffers unchanged.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/arm64cpuid.pl lines 171–203 (CRYPTO_memcmp)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_CRYPTO_memcmp :
    ∀ roA roB : Bool, publicOk "CRYPTO_memcmp" (fun _ _ => bcmpSpecRO roA roB) := by
  sorry

end AesGcmDebianAll

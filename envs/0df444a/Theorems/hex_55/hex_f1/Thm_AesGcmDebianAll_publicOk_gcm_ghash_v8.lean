-- Prove2me | Theorems.hex_55.hex_f1.Thm_AesGcmDebianAll_publicOk_gcm_ghash_v8
-- name    : AesGcmDebianAll.publicOk_gcm_ghash_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:10:42.114534+00:00
-- url     : https://prove2.me/theorems/55f18537-3173-5246-b80e-b206dbcd1d3b
-- title:
--   ghashv8-armx.pl, gcm_ghash_v8 — continues GHASH from Xi over the whole blocks of the input
-- statement:
--   Total correctness of the exported function `gcm_ghash_v8(Xi, Htable, inp, len)` (`x0`–`x3`) in Debian's AArch64 object code of OpenSSL's `ghashv8-armx.pl`, under the contract `ghashSpec`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU reporting FP, Advanced SIMD and PMULL (`ReqPmull`), every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the statement asserts nothing. Ghost $(roH, roI, H, xi, m)$.
--   - **Before:** the 16 owned bytes $xi$ at `Xi`; `htable H` at `Htable`; the bytes $m$ at `inp` (each owned or read-only); `len` $= |m|$, a nonzero multiple of 16. No stack.
--   - **After:** at `Xi` the bytes `ghashFrom H xi m`: SP 800-38D's GHASH continued from $Y_0 = xi$ over the 16-byte blocks $M_i$ of $m$, $Y_i = (Y_{i-1} \oplus M_i) \bullet H$; the table and $m$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 355–361 (gcm_ghash_v8)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_gcm_ghash_v8 :
    publicOk "gcm_ghash_v8" (onCpu ReqPmull AesGcmDebian.ghashSpec) := by
  sorry

end AesGcmDebianAll

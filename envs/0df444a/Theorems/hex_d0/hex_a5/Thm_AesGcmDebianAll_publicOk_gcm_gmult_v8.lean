-- Prove2me | Theorems.hex_d0.hex_a5.Thm_AesGcmDebianAll_publicOk_gcm_gmult_v8
-- name    : AesGcmDebianAll.publicOk_gcm_gmult_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-02T00:10:11.325331+00:00
-- url     : https://prove2.me/theorems/d0a5a85f-b489-5427-a11f-607a7d004b55
-- title:
--   ghashv8-armx.pl, gcm_gmult_v8 — multiplies the hash value Xi by H in GF(2¹²⁸)
-- statement:
--   Total correctness of the exported function `gcm_gmult_v8(Xi, Htable)` (`x0`, `x1`) in Debian's AArch64 object code of OpenSSL's `ghashv8-armx.pl`, under the contract `gmultSpec`, `publicOk` (bundle `AesGcmDebianAll_Spec`): on the semantics with CPU features (`Arm64.V2.isa`), for every CPU reporting FP, Advanced SIMD and PMULL (`ReqPmull`), every placement of `opensslDebianAesGcmAllLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, with every byte the precondition owns or reads below $2^{48}$ (`UserSpace.Spec.within`), execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's read-only data objects lent and handed back unchanged. On a CPU without these features the statement asserts nothing. Ghost $(ro, H, xi)$.
--   - **Before:** the 16 owned bytes $xi$ at `Xi`; `htable H` (192 bytes, owned or read-only) at `Htable`. No stack.
--   - **After:** at `Xi` the 16 bytes of the block $xi \bullet H$, with `•` SP 800-38D's multiplication (`Sp80038D.mul`, Algorithm 1) and blocks in the standard's byte order; `htable H` handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 300–304 (gcm_gmult_v8)

import Definitions.hex_44.hex_24.Def_AesGcmDebianAll_Spec

namespace AesGcmDebianAll

theorem publicOk_gcm_gmult_v8 :
    publicOk "gcm_gmult_v8" (onCpu ReqPmull AesGcmDebian.gmultSpec) := by
  sorry

end AesGcmDebianAll

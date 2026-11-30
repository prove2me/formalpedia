-- Prove2me | Theorems.hex_ad.hex_fd.Thm_AesGcmDebian_publicOk_gcm_gmult_v8
-- name    : AesGcmDebian.publicOk_gcm_gmult_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T16:45:22.436383+00:00
-- url     : https://prove2.me/theorems/adfdef20-0d1b-4f4f-bbe3-13d623bdb8d3
-- title:
--   ghashv8-armx.pl, gcm_gmult_v8 — multiplies the hash value Xi by H in GF(2¹²⁸)
-- statement:
--   Total correctness of the exported function `gcm_gmult_v8(Xi, Htable)` (`x0`, `x1`) in Debian's AArch64 object code of OpenSSL's `ghashv8-armx.pl`, under the contract `gmultSpec`, `publicOk` (bundle `AesGcmDebian_Spec`): for every placement of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged. Ghost $(ro, H, xi)$.
--   - **Before:** the 16 owned bytes $xi$ at `Xi`; `htable H` (192 bytes, owned or read-only) at `Htable`. No stack.
--   - **After:** at `Xi` the 16 bytes of the block $xi \bullet H$, with `•` SP 800-38D's multiplication (`Sp80038D.mul`, Algorithm 1) and blocks in the standard's byte order; `htable H` handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 300–304 (gcm_gmult_v8)

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_gcm_gmult_v8 :
    publicOk "gcm_gmult_v8" (fun _ => gmultSpec) := by
  sorry

end AesGcmDebian

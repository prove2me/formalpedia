-- Prove2me | Theorems.hex_d4.hex_97.Thm_AesGcmDebian_publicOk_gcm_ghash_v8
-- name    : AesGcmDebian.publicOk_gcm_ghash_v8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-28T16:52:47.812056+00:00
-- url     : https://prove2.me/theorems/d497da69-585f-5563-a230-461c44725bba
-- title:
--   ghashv8-armx.pl, gcm_ghash_v8 — continues GHASH from Xi over the whole blocks of the input
-- statement:
--   Total correctness of the exported function `gcm_ghash_v8(Xi, Htable, inp, len)` (`x0`–`x3`) in Debian's AArch64 object code of OpenSSL's `ghashv8-armx.pl`, under the contract `ghashSpec`, `publicOk` (bundle `AesGcmDebian_Spec`): for every placement of `opensslDebianAesGcmLib` and every hook table with `EnvOk`, at the function's address, for every frame and every entry state satisfying the precondition, execution terminates and returns with the stack pointer and the callee-saved registers restored, the frame untouched and the postcondition holding, the library's data objects lent and handed back unchanged. Ghost $(roH, roI, H, xi, m)$.
--   - **Before:** the 16 owned bytes $xi$ at `Xi`; `htable H` at `Htable`; the bytes $m$ at `inp` (each owned or read-only); `len` $= |m|$, a nonzero multiple of 16. No stack.
--   - **After:** at `Xi` the bytes `ghashFrom H xi m`: SP 800-38D's GHASH continued from $Y_0 = xi$ over the 16-byte blocks $M_i$ of $m$, $Y_i = (Y_{i-1} \oplus M_i) \bullet H$; the table and $m$ handed back.
-- source:
--   OpenSSL 3.5.9 (https://github.com/openssl/openssl/tree/openssl-3.5.9), crypto/modes/asm/ghashv8-armx.pl lines 355–361 (gcm_ghash_v8)

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

namespace AesGcmDebian

theorem publicOk_gcm_ghash_v8 :
    publicOk "gcm_ghash_v8" (fun _ => ghashSpec) := by
  sorry

end AesGcmDebian

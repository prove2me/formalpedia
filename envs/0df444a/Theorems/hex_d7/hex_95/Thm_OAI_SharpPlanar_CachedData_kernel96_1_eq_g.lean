-- Prove2me | Theorems.hex_d7.hex_95.Thm_OAI_SharpPlanar_CachedData_kernel96_1_eq_g
-- name    : OAI.SharpPlanar.CachedData.kernel96_1_eq_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:04:33.512569+00:00
-- url     : https://prove2.me/theorems/d7952d7d-aaef-46d4-abfe-887972dda24c
-- title:
--   OAI.SharpPlanar.CachedData.kernel96_1_eq_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.kernel96_1_eq` of [lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues100.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues100.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma kernel96_1_eq_g (j : Fin 6) (i k : Fin 16) : kernel96_1Expr j i k = kernel96_1 j i k
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.CachedData.kernel96_1` (definitions bundle `OAIQ098G1452` of this split); `OAI.SharpPlanar.CachedData.kernel96_1Expr` (definitions bundle `OAIQ098G1454` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.tm0_96_1.KContains_g` and `OAI.SharpPlanar.CachedData.tm1_96_1.KContains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/KernelValues100.lean (declaration OAI.SharpPlanar.CachedData.kernel96_1_eq)

import Mathlib
import Definitions.hex_6b.hex_e9.Def_OAIQ098G1454

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma kernel96_1_eq_g (j : Fin 6) (i k : Fin 16) : kernel96_1Expr j i k = kernel96_1 j i k := by
  sorry
end SharpPlanar.CachedData

end OAI
end

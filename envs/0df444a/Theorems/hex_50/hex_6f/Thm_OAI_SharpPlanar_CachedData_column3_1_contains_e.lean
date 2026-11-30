-- Prove2me | Theorems.hex_50.hex_6f.Thm_OAI_SharpPlanar_CachedData_column3_1_contains_e
-- name    : OAI.SharpPlanar.CachedData.column3_1_contains_e
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-05T22:10:35.588907+00:00
-- url     : https://prove2.me/theorems/506f971c-3bad-4597-8e16-dc181d69de80
-- title:
--   OAI.SharpPlanar.CachedData.column3_1_contains_e: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.column3_1_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/Columns10.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns10.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact`):
--
--   ```lean
--   lemma column3_1_contains_e (j : Fin 6) (i k : Fin 16) :
--       (column3_1 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*basisFunction true 3 j.val (quadraturePoint j.val (16*i.val+k.val)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.fejerWeight`, `OAI.SharpPlanar.IntegerBasis.basisFunction` and `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098E018` of this split); `OAI.SharpPlanar.CachedData.column3_1` (definitions bundle `OAIQ098E025` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098E031` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.CachedData.tableTerm3_contains_e`, `OAI.SharpPlanar.Numerical.Lmat_column_e`, `OAI.SharpPlanar.Numerical.defectminus_norm_e`, `OAI.SharpPlanar.Numerical.defectplus_norm_e`, `OAI.SharpPlanar.Numerical.dentry0_4_contains_e`, `OAI.SharpPlanar.Numerical.dentry1_4_contains_e`, `OAI.SharpPlanar.Numerical.dentry3_4_contains_e`, `OAI.SharpPlanar.Numerical.dentry4_4_contains_e`, `OAI.SharpPlanar.Numerical.dentry5_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry0_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry10_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry11_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry1_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry2_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry4_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry5_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry6_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry7_4_contains_e`, `OAI.SharpPlanar.Numerical.lentry8_4_contains_e` and `OAI.SharpPlanar.Numerical.lentry9_4_contains_e` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/Columns10.lean (declaration OAI.SharpPlanar.CachedData.column3_1_contains)

import Mathlib
import Definitions.hex_c6.hex_d4.Def_OAIQ098E031

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid IntegerAlpha IntegerCompact
lemma column3_1_contains_e (j : Fin 6) (i k : Fin 16) :
    (column3_1 j i k).Contains ((fejerWeight (16*i.val+k.val):ℂ)*basisFunction true 3 j.val (quadraturePoint j.val (16*i.val+k.val))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end

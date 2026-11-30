-- Prove2me | Theorems.hex_52.hex_10.Thm_OAI_SharpPlanar_CachedData_mpower0_21_contains_g
-- name    : OAI.SharpPlanar.CachedData.mpower0_21_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T21:11:05.906215+00:00
-- url     : https://prove2.me/theorems/5210d6be-39ab-48ab-a223-779941ae8b5d
-- title:
--   OAI.SharpPlanar.CachedData.mpower0_21_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.mpower0_21_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers25.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers25.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma mpower0_21_contains_g (j : Fin 6) (i k : Fin 16) :
--       (mpower0_21 j i k).Contains (momentPower 21 ((quadraturePoint j.val (16*i.val+k.val))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.momentPower` (definitions bundle `OAIQ098G1643` of this split); `OAI.SharpPlanar.CachedData.mpower0_21` (definitions bundle `OAIQ098G428` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein0.N1_right.t21_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t20_contains_g`, `OAI.SharpPlanar.Bernstein1.N0_right.t21_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_left.t20_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t19_contains_g`, `OAI.SharpPlanar.Bernstein1.N1_right.t20_contains_g`, `OAI.SharpPlanar.CachedData.hm1_1_0_21.realContains_g`, `OAI.SharpPlanar.CachedData.mpower0_23_contains_g` and `OAI.SharpPlanar.CachedData.mpower0_24_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/MomentPowers25.lean (declaration OAI.SharpPlanar.CachedData.mpower0_21_contains)

import Mathlib
import Definitions.hex_21.hex_2f.Def_OAIQ098G072
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_31.hex_2e.Def_OAIQ098G428
import Definitions.hex_a8.hex_06.Def_OAIQ098G1643

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
lemma mpower0_21_contains_g (j : Fin 6) (i k : Fin 16) :
    (mpower0_21 j i k).Contains (momentPower 21 ((quadraturePoint j.val (16*i.val+k.val)))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end

-- Prove2me | Theorems.hex_bf.hex_f9.Thm_OAI_SharpPlanar_CachedData_hk33_1_3_contains_g
-- name    : OAI.SharpPlanar.CachedData.hk33_1_3_contains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T21:59:01.657127+00:00
-- url     : https://prove2.me/theorems/bff98371-c622-4fd9-8c27-434e835ef273
-- title:
--   OAI.SharpPlanar.CachedData.hk33_1_3_contains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hk33_1_3_contains` of [lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders33.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders33.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData`, with `open IntegerIntervals IntegerBasis IntegerGrid Numerical`):
--
--   ```lean
--   lemma hk33_1_3_contains_g (j : Fin 6) (i k : Fin 16) :
--       (hk33_1_3 j i k).Contains (fullFactor true 33 3 (quadraturePoint j.val (16*i.val+k.val)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerGrid.quadraturePoint` (definitions bundle `OAIQ098G072` of this split); `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.fullFactor` (definitions bundle `OAIQ098G1680` of this split); `OAI.SharpPlanar.CachedData.hk33_1_3` (definitions bundle `OAIQ098G618` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein33.N0_left.t1_contains_g`, `OAI.SharpPlanar.Bernstein33.N0_right.t1_contains_g` and `OAI.SharpPlanar.Bernstein33.N1_left.t1_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighHeaders33.lean (declaration OAI.SharpPlanar.CachedData.hk33_1_3_contains)

import Mathlib
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_63.hex_25.Def_OAIQ098G618
import Definitions.hex_1f.hex_6a.Def_OAIQ098G1680

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
lemma hk33_1_3_contains_g (j : Fin 6) (i k : Fin 16) :
    (hk33_1_3 j i k).Contains (fullFactor true 33 3 (quadraturePoint j.val (16*i.val+k.val))) := by
  sorry
end SharpPlanar.CachedData

end OAI
end

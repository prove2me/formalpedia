-- Prove2me | Theorems.hex_80.hex_ed.Thm_OAI_SharpPlanar_CachedData_hm7_0_1_14_realContains_g
-- name    : OAI.SharpPlanar.CachedData.hm7_0_1_14.realContains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T05:06:17.931879+00:00
-- url     : https://prove2.me/theorems/80ed2085-2df2-4002-b768-a47fd03c42ab
-- title:
--   OAI.SharpPlanar.CachedData.hm7_0_1_14.realContains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hm7_0_1_14.realContains` of [lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock7_12.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock7_12.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.hm7_0_1_14`, with `open IntegerIntervals IntegerBasis IntegerGrid Numerical`):
--
--   ```lean
--   lemma realContains_g : realAnswer.Contains (fullMoment false true 7 14)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.RBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.CachedData.hm7_0_1_14.realAnswer` (definitions bundle `OAIQ098G1319` of this split); `OAI.SharpPlanar.fullMoment` (definitions bundle `OAIQ098G1682` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein7.N1_left.t12_contains_g` and `OAI.SharpPlanar.Bernstein7.N1_right.t12_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock7_12.lean (declaration OAI.SharpPlanar.CachedData.hm7_0_1_14.realContains)

import Mathlib
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_1d.hex_6e.Def_OAIQ098G1319
import Definitions.hex_ef.hex_af.Def_OAIQ098G1682

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
namespace hm7_0_1_14
lemma realContains_g : realAnswer.Contains (fullMoment false true 7 14) := by
  sorry
end hm7_0_1_14
end SharpPlanar.CachedData

end OAI
end

-- Prove2me | Theorems.hex_c5.hex_de.Thm_OAI_SharpPlanar_CachedData_hm1_0_0_20_checked_g
-- name    : OAI.SharpPlanar.CachedData.hm1_0_0_20.checked_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-08T22:01:10.77625+00:00
-- url     : https://prove2.me/theorems/c5de9456-7c2a-4b46-85e8-b73009587dfc
-- title:
--   OAI.SharpPlanar.CachedData.hm1_0_0_20.checked_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hm1_0_0_20.checked` of [lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments1_2.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments1_2.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.hm1_0_0_20`, with `open IntegerIntervals IntegerBasis IntegerGrid`):
--
--   ```lean
--   lemma checked_g : cachedMomentRuleBox density0 hk1_0_20 = ans
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox` (definitions bundle `OAIQ098G017` of this split); `OAI.SharpPlanar.IntegerBasis.cachedMomentRuleBox` (definitions bundle `OAIQ098G079` of this split); `OAI.SharpPlanar.CachedData.density0` (definitions bundle `OAIQ098G395` of this split); `OAI.SharpPlanar.CachedData.hk1_0_20` (definitions bundle `OAIQ098G546` of this split); `OAI.SharpPlanar.CachedData.hm1_0_0_20.ans` (definitions bundle `OAIQ098G937` of this split).
--
--   **Used by.** The proof of `OAI.SharpPlanar.Bernstein1.N0_right.t19_contains_g` of this split imports it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/HighMoments1_2.lean (declaration OAI.SharpPlanar.CachedData.hm1_0_0_20.checked)

import Mathlib
import Definitions.hex_4d.hex_d0.Def_OAIQ098G079
import Definitions.hex_f4.hex_94.Def_OAIQ098G395
import Definitions.hex_eb.hex_51.Def_OAIQ098G546
import Definitions.hex_ca.hex_92.Def_OAIQ098G937

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid
namespace hm1_0_0_20
lemma checked_g : cachedMomentRuleBox density0 hk1_0_20 = ans := by
  sorry
end hm1_0_0_20
end SharpPlanar.CachedData

end OAI
end

-- Prove2me | Theorems.hex_b6.hex_c2.Thm_OAI_SharpPlanar_CachedData_hm37_1_0_10_atomContains_g
-- name    : OAI.SharpPlanar.CachedData.hm37_1_0_10.atomContains_g
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-09T17:18:18.438954+00:00
-- url     : https://prove2.me/theorems/b6c2886c-d625-4b17-9297-08e5afd23152
-- title:
--   OAI.SharpPlanar.CachedData.hm37_1_0_10.atomContains_g: intermediate lemma from OpenAI, A sharp Fourier certificate for planar circle packing (result family 090)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.sharp_fourier_certificate`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *A sharp Fourier certificate for planar circle packing (result family 090)*, OpenAI Math Release, September 23, 2026, result family 90, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.SharpPlanar.CachedData.hm37_1_0_10.atomContains` of [lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock37_1.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock37_1.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.SharpPlanar.CachedData.hm37_1_0_10`, with `open IntegerIntervals IntegerBasis IntegerGrid Numerical`):
--
--   ```lean
--   lemma atomContains_g : atomAnswer.Contains (fullMomentAtom true false 37 10)
--   ```
--
--   **Definitions.** The statement is written with `OAI.SharpPlanar.IntegerIntervals.CBox.Contains` (definitions bundle `OAIQ098G083` of this split); `OAI.SharpPlanar.CachedData.hm37_1_0_10.atomAnswer` (definitions bundle `OAIQ098G1168` of this split); `OAI.SharpPlanar.fullMomentAtom` (definitions bundle `OAIQ098G1680` of this split).
--
--   **Used by.** The proofs of `OAI.SharpPlanar.Bernstein37.N1_left.t8_contains_g` and `OAI.SharpPlanar.Bernstein37.N1_right.t8_contains_g` of this split import it.
-- source:
--   OpenAI, A sharp Fourier certificate for planar circle packing (result family 090), OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 90; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/A-sharp-Fourier-certificate-for-planar-circle-packing-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/PlanarPacking/Certificate/LowBlock37_1.lean (declaration OAI.SharpPlanar.CachedData.hm37_1_0_10.atomContains)

import Mathlib
import Definitions.hex_15.hex_ea.Def_OAIQ098G083
import Definitions.hex_4e.hex_5c.Def_OAIQ098G1168
import Definitions.hex_1f.hex_6a.Def_OAIQ098G1680

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace SharpPlanar.CachedData
open IntegerIntervals IntegerBasis IntegerGrid Numerical
namespace hm37_1_0_10
lemma atomContains_g : atomAnswer.Contains (fullMomentAtom true false 37 10) := by
  sorry
end hm37_1_0_10
end SharpPlanar.CachedData

end OAI
end

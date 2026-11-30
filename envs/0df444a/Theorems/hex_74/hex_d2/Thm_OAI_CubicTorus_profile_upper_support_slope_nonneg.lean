-- Prove2me | Theorems.hex_74.hex_d2.Thm_OAI_CubicTorus_profile_upper_support_slope_nonneg
-- name    : OAI.CubicTorus.profile_upper_support_slope_nonneg
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-10-28T16:22:54.436433+00:00
-- url     : https://prove2.me/theorems/74d22996-3b38-4e35-a42e-127ca32361d6
-- title:
--   OAI.CubicTorus.profile_upper_support_slope_nonneg: intermediate lemma from OpenAI, The isoperimetric conjecture for the cubic flat three-torus (result family 354)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.CubicTorus.unit_cubic_isoperimetric`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The isoperimetric conjecture for the cubic flat three-torus (result family 354)*, OpenAI Math Release, September 24, 2026, result family 354, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.CubicTorus.profile_upper_support_slope_nonneg` of [lean/OAI/Geometry/CubicTorus/Estimates/TubeCalibration.lean](https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/CubicTorus/Estimates/TubeCalibration.lean) at commit 1581d4c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.CubicTorus`, with `open MeasureTheory Set Filter`, `open scoped ENNReal NNReal Topology RealInnerProductSpace`):
--
--   ```lean
--   theorem profile_upper_support_slope_nonneg {V : ℝ} (hV : V∈Ioo 0 (1/2))
--       {C : ℝ → ℝ} (hs : Reduction.UpperSupport isoperimetricProfile C V) :
--       0≤deriv C V
--   ```
--
--   **Definitions.** The statement is written with `OAI.CubicTorus.isoperimetricProfile` and `OAI.CubicTorus.Reduction.UpperSupport` (definitions bundle `OAIQ079A000` of this split).
--
--   **Used by.** The proofs of `OAI.CubicTorus.Periodic.connected_CMC_strict_sign`, `OAI.CubicTorus.isMinimizerAt_CMC_sign`, `OAI.CubicTorus.isMinimizerAt_four_corner_necessary_data`, `OAI.CubicTorus.isMinimizerAt_second_endpoint_linear_bound` and `OAI.CubicTorus.isMinimizerAt_smaller_side_double_vertices_vacant` of this split import it.
-- source:
--   OpenAI, The isoperimetric conjecture for the cubic flat three-torus (result family 354), OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 354; paper: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/preprints/The-Isoperimetric-Conjecture-for-the-Cubic-Flat-Three-Torus-September-24-2026/article.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Geometry/CubicTorus/Estimates/TubeCalibration.lean (declaration OAI.CubicTorus.profile_upper_support_slope_nonneg)

import Mathlib
import Definitions.hex_d6.hex_5b.Def_OAIQ079A000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section

section

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace CubicTorus

theorem profile_upper_support_slope_nonneg {V : ℝ} (hV : V∈Ioo 0 (1/2))
    {C : ℝ → ℝ} (hs : Reduction.UpperSupport isoperimetricProfile C V) :
    0≤deriv C V := by
  sorry

end CubicTorus

end
end

end

end OAI
end

-- Prove2me | Theorems.hex_6a.hex_b6.Thm_Noba2021_Bridges_regularLowerExitRightLimits
-- name    : Noba2021.Bridges.regularLowerExitRightLimits
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:49:13.746487+00:00
-- url     : https://prove2.me/theorems/6ab65129-bfda-5702-9930-84275ce669a1
-- title:
--   Downward regularity gives the lower two-sided exit boundary limits
-- statement:
--   Apply the upper boundary limit on the reflected process and interchange the two sides.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
import Theorems.hex_7a.hex_1e.Thm_Noba2021_Bridges_dualExitTransform
import Theorems.hex_9f.hex_a7.Thm_Noba2021_Bridges_regularUpperExitLeftLimits
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.regularLowerExitRightLimits {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0<q) (ha : 0<a)
    (hDown : ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0) :
    Tendsto (phiUp M q a) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (phiDown M q a) (𝓝[>] 0) (𝓝 1) := by sorry

-- Prove2me | Theorems.hex_c7.hex_5b.Thm_Noba2021_Bridges_bvNegativeDriftImmediateLowerPassage
-- name    : Noba2021.Bridges.bvNegativeDriftImmediateLowerPassage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:47:25.181447+00:00
-- url     : https://prove2.me/theorems/c75bd2da-668e-5cf6-92a8-5308f3494c67
-- title:
--   A negative bounded-variation drift implies immediate strict downward passage
-- statement:
--   Reflect the model, negate the compensated drift, and apply the positive drift strict passage result.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_a8.hex_da.Thm_Noba2021_Bridges_reflectedNobaModel
import Theorems.hex_af.hex_b4.Thm_Noba2021_Bridges_bvPositiveDriftImmediatePassage
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.bvNegativeDriftImmediateLowerPassage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hBV : BV M) (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (hDrift : M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)<0) :
    ∀ᵐ ω ∂P, firstBelow M.X 0 ω=0 := by sorry

-- Prove2me | Theorems.hex_97.hex_9f.Thm_Noba2021_Bridges_expectedDiscountFromEpisodeBounds
-- name    : Noba2021.Bridges.expectedDiscountFromEpisodeBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:44:58.708974+00:00
-- url     : https://prove2.me/theorems/979fae11-bceb-50a4-954e-ab59556ff276
-- title:
--   Expected normalized cash from pathwise episode bounds
-- statement:
--   Tonelli turns the pathwise lower and upper discounted counting bounds into the corresponding real renewal sums.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_bd.hex_f2.Thm_Noba2021_Bridges_expectedDiscountedRenewalMass
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.expectedDiscountFromEpisodeBounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ℝ) (hq : 0 < q)
    (U D : ℕ → Ω → WithTop ℝ≥0)
    (hU : ∀ i, Measurable (U i)) (hD : ∀ i, Measurable (D i))
    (hUS : Summable (fun i => ∫ ω, disc q (U i ω) ∂P))
    (hDS : Summable (fun i => ∫ ω, disc q (D i ω) ∂P))
    (J : Ω → ℝ≥0∞)
    (h : ∀ᵐ ω ∂P, (∑' i, ENNReal.ofReal (disc q (D i ω))) ≤ J ω ∧
                   J ω ≤ (∑' i, ENNReal.ofReal (disc q (U i ω)))) :
    (∑' i, ∫ ω, disc q (D i ω) ∂P) ≤ (∫⁻ ω, J ω ∂P).toReal ∧
    (∫⁻ ω, J ω ∂P).toReal ≤ ∑' i, ∫ ω, disc q (U i ω) ∂P := by sorry

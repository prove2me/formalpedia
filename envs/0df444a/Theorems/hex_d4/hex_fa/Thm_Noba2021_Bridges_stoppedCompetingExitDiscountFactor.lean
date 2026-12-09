-- Prove2me | Theorems.hex_d4.hex_fa.Thm_Noba2021_Bridges_stoppedCompetingExitDiscountFactor
-- name    : Noba2021.Bridges.stoppedCompetingExitDiscountFactor
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T15:42:09.632204+00:00
-- url     : https://prove2.me/theorems/d4fa6e34-f0b5-57b5-9ba7-0ef3c1a11386
-- title:
--   Discounted future factor on a competing-exit event
-- statement:
--   Compare two stopping times in the stopped sigma field and use the exact strong Markov expectation product.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Theorems.hex_07.hex_31.Thm_Noba2021_Bridges_stoppedFutureDiscountFactor
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedCompetingExitDiscountFactor {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (q : ℝ) (hq : 0 < q)
    (G : (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    (∫ ω, (if τ ω < σ ω then disc q (τ ω) else 0) *
        G (fun u => M.X (s ω+u) ω-M.X (s ω) ω) ∂P) =
      (∫ ω, if τ ω < σ ω then disc q (τ ω) else 0 ∂P) *
        ∫ ω, G (fun u => M.X u ω) ∂P := by sorry

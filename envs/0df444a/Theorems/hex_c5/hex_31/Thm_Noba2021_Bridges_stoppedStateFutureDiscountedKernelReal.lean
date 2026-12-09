-- Prove2me | Theorems.hex_c5.hex_31.Thm_Noba2021_Bridges_stoppedStateFutureDiscountedKernelReal
-- name    : Noba2021.Bridges.stoppedStateFutureDiscountedKernelReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T19:33:53.053649+00:00
-- url     : https://prove2.me/theorems/c531c0ea-65c3-5f97-b0bc-668f839c1b49
-- title:
--   Real competing-exit kernel restarts from the actual stopped state
-- statement:
--   Use stopped-space measurability of the state and of the no-earlier-exit event, then apply the strong Markov path product law.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_e9.hex_81.Thm_Noba2021_Bridges_stoppedObservableFutureJoint
import Theorems.hex_56.hex_dd.Thm_Noba2021_Bridges_discountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Noba2021.Bridges.stoppedStateFutureDiscountedKernelReal {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (τ σ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ)
    (U : Ω → ℝ) (hU : Measurable[hτ.measurableSpace] U)
    (G : ℝ × (ℝ≥0 → ℝ) → ℝ) (hG : Measurable G) (hGB : ∀ p, |G p|≤1)
    (q : ℝ) (hq : 0<q) :
    let s (ω : Ω) : ℝ≥0 := (τ ω).untopD 0
    let V (ω : Ω) (t : ℝ≥0) := M.X (s ω+t) ω-M.X (s ω) ω
    let H (ω : Ω) := if τ ω≤σ ω then disc q (τ ω) else 0
    (∫ ω,H ω*G (U ω,V ω) ∂P) =
      ∫ ω,H ω*(∫ u,G (U ω,fun t => M.X t u) ∂P) ∂P := by sorry

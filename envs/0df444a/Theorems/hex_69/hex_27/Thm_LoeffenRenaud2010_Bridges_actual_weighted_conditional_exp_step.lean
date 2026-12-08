-- Prove2me | Theorems.hex_69.hex_27.Thm_LoeffenRenaud2010_Bridges_actual_weighted_conditional_exp_step
-- name    : LoeffenRenaud2010.Bridges.actual_weighted_conditional_exp_step
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T14:24:27.196486+00:00
-- url     : https://prove2.me/theorems/6927464c-087d-59bf-b914-c3733ed65b11
-- title:
--   Original Lévy exponential expectation with a bounded past weight
-- statement:
--   Pull the original bounded past weight out of conditional expectation, then apply the exact original-Lévy increment transform.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_weighted_conditional_exp_step {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (θ : ℝ) (hθ : 0 ≤ θ)
    (W : Ω → ℝ) (hW : StronglyMeasurable[𝓕 s] W)
    (C : ℝ) (hC : ∀ᵐ w ∂P, ‖W w‖ ≤ C) :
    Integrable (fun w => W w*Real.exp (θ*X.X t w)) P ∧
    Integrable (fun w => W w*Real.exp (θ*X.X s w)) P ∧
    (∫ w, W w*Real.exp (θ*X.X t w) ∂P) =
      Real.exp (((t - s : ℝ≥0) : ℝ) * X.ψ θ) *
        (∫ w, W w*Real.exp (θ*X.X s w) ∂P) := by
  sorry

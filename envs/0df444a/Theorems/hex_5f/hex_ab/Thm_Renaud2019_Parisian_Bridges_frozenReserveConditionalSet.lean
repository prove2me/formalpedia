-- Prove2me | Theorems.hex_5f.hex_ab.Thm_Renaud2019_Parisian_Bridges_frozenReserveConditionalSet
-- name    : Renaud2019.Parisian.Bridges.frozenReserveConditionalSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:49:44.854655+00:00
-- url     : https://prove2.me/theorems/5fab3c5d-8f6a-5574-8710-db50fdc53d70
-- title:
--   Frozen random-reserve increment on an adapted event
-- statement:
--   On a past-measurable bounded reserve event, the integrated frozen transition is exactly the expected payoff after the actual source increment. Clipping outside the event supplies integrability without assuming any absolute moment of the source increment.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_06.hex_df.Thm_AvramDividend_Classical_levy_increment_condExp_integrable_adapted_reserve_lipschitz
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.frozenReserveConditionalSet {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0 ≤ K) (hLip : ∀ u v, |f u-f v| ≤ K*|u-v|)
    (hBound : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (U : Ω → ℝ)
    (hU : Measurable[𝓕 s] U) (S : Set Ω) (hS : MeasurableSet[𝓕 s] S)
    (R : ℝ) (hR : 0 ≤ R) (hB : ∀ ω ∈ S, U ω ∈ Icc (-R) R) :
    (∫ ω in S, ∫ η, f (U ω+L.X (t-s) η) ∂P ∂P) =
      ∫ ω in S, f (U ω+(L.X t ω-L.X s ω)) ∂P := by sorry

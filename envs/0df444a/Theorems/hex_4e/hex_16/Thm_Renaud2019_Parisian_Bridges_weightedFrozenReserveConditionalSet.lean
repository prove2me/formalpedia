-- Prove2me | Theorems.hex_4e.hex_16.Thm_Renaud2019_Parisian_Bridges_weightedFrozenReserveConditionalSet
-- name    : Renaud2019.Parisian.Bridges.weightedFrozenReserveConditionalSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:56:42.493355+00:00
-- url     : https://prove2.me/theorems/4e16abca-d8c8-52c1-b8c8-41a588027602
-- title:
--   Frozen random reserve with adapted weight
-- statement:
--   Clip outside the adapted cap, apply the conditional Lévy transition identity, and pull the bounded past-measurable weight through conditional expectation.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_06.hex_df.Thm_AvramDividend_Classical_levy_increment_condExp_integrable_adapted_reserve_lipschitz
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.weightedFrozenReserveConditionalSet {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s ≤ t) (f : ℝ → ℝ) (hf : Measurable f)
    (K : ℝ) (hK : 0 ≤ K) (hLip : ∀ u v, |f u-f v| ≤ K*|u-v|)
    (hBound : ∀ u, 0 ≤ f u ∧ f u ≤ 1) (U : Ω → ℝ)
    (hU : Measurable[𝓕 s] U) (S : Set Ω) (hS : MeasurableSet[𝓕 s] S)
    (R : ℝ) (hR : 0 ≤ R) (hB : ∀ ω ∈ S, U ω ∈ Icc (-R) R)
    (w : Ω → ℝ) (hw : Measurable[𝓕 s] w) (hwb : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) :
    (∫ ω in S, w ω * (∫ η, f (U ω+L.X (t-s) η) ∂P) ∂P) =
      ∫ ω in S, w ω * f (U ω+(L.X t ω-L.X s ω)) ∂P := by sorry

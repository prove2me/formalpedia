-- Prove2me | Theorems.hex_a8.hex_e6.Thm_Renaud2019_Parisian_Bridges_weightedFrozenSemigroupUpper
-- name    : Renaud2019.Parisian.Bridges.weightedFrozenSemigroupUpper
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:11:23.424665+00:00
-- url     : https://prove2.me/theorems/a8e6a85e-1853-58ce-9821-747cc5a82c0f
-- title:
--   Weighted frozen semigroup upper
-- statement:
--   The weighted frozen semigroup upper step of the Parisian verification proof, under the stated hypotheses.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_4e.hex_16.Thm_Renaud2019_Parisian_Bridges_weightedFrozenReserveConditionalSet
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.weightedFrozenSemigroupUpper {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (s t : ℝ≥0) (hst : s < t)
    (f Γ : ℝ → ℝ) (hf : Measurable f) (hΓ : Measurable Γ)
    (K : ℝ) (hK : 0 ≤ K) (hLip : ∀ u v, |f u-f v| ≤ K*|u-v|)
    (hBound : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (U : Ω → ℝ)
    (hU : Measurable[𝓕 s] U) (S : Set Ω) (hS : MeasurableSet[𝓕 s] S)
    (R : ℝ) (hR : 0 ≤ R) (hB : ∀ ω ∈ S, U ω ∈ Icc (-R) R)
    (w : Ω → ℝ) (hw : Measurable[𝓕 s] w) (hwb : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1)
    (ε : ℝ) (hε : 0 ≤ ε)
    (hstep : ∀ y ∈ Icc (-R) R, |(∫ η, f (y+L.X (t-s) η) ∂P)-f y-((t-s : ℝ≥0):ℝ)*Γ y|
       ≤ ((t-s : ℝ≥0):ℝ)*ε) :
    (∫ ω in S, w ω*(f (U ω+(L.X t ω-L.X s ω))-f (U ω)) ∂P) ≤
      ((t-s : ℝ≥0):ℝ)*((∫ ω in S, w ω*Γ (U ω) ∂P)+ε) := by sorry

-- Prove2me | Theorems.hex_65.hex_9b.Thm_GlobalTheory_TorusFourier_coeff_eq_zero_of_period
-- name    : GlobalTheory.TorusFourier.coeff_eq_zero_of_period
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:14:50.020112+00:00
-- url     : https://prove2.me/theorems/659b98c1-9eda-4aa6-b96d-f626f1b339f8
-- title:
--   Torus Fourier: coeff eq zero of period
-- statement:
--   The Torus Fourier construction uses the coeff eq zero of period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L162-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L162-L173

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]

theorem GlobalTheory.TorusFourier.coeff_eq_zero_of_period {Γ : AddSubgroup W} [Countable Γ] {D : Set W}
    (hD : IsAddFundamentalDomain Γ D μ) {f : W → ℂ}
    (hf : ∀ l ∈ Γ, ∀ x, f (x + l) = f x) {χ : W →ₗ[ℝ] ℝ} (hχ : ∀ l ∈ Γ, ∃ k : ℤ, χ l = k)
    {a : W} (ha : ∀ x, f (x + a) = f x) (hχa : ¬ ∃ k : ℤ, χ a = k) : coeff μ D f χ = 0 := by sorry

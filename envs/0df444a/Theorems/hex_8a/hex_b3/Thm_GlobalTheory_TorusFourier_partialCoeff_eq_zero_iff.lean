-- Prove2me | Theorems.hex_8a.hex_b3.Thm_GlobalTheory_TorusFourier_partialCoeff_eq_zero_iff
-- name    : GlobalTheory.TorusFourier.partialCoeff_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:04:16.633702+00:00
-- url     : https://prove2.me/theorems/8ab394b0-3f1c-59e9-84be-427e89d8627d
-- title:
--   Torus Fourier: partial Coeff eq zero iff
-- statement:
--   The Torus Fourier construction uses the partial Coeff eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L397-L410
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/CountableOfIsAddFundamentalDomain.lean#L397-L410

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
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [FiniteDimensional ℝ W₁]
  [MeasurableSpace W₁] [BorelSpace W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure]

theorem GlobalTheory.TorusFourier.partialCoeff_eq_zero_iff (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L]
    {D : Set W} (hD : IsAddFundamentalDomain L D μ) {L₁ : AddSubgroup W₁} {D₁ : Set W₁}
    (hD₁ : IsAddFundamentalDomain L₁ D₁ μ₁) (h0 : μ₁ D₁ ≠ 0) (h1 : μ₁ D₁ ≠ ⊤)
    (j : W₁ →ₗ[ℝ] W) {f : W → ℂ} (hc : Continuous f) (hf : ∀ l ∈ L, ∀ x, f (x + l) = f x)
    (hf₁ : ∀ l ∈ L₁, ∀ x, f (x + j l) = f x)
    {ν : W₁ →ₗ[ℝ] ℝ} (hν : ∀ l ∈ L₁, ∃ k : ℤ, ν l = k) :
    partialCoeff μ₁ D₁ j f ν = 0 ↔
      ∀ χ : W →ₗ[ℝ] ℝ, (∀ l ∈ L, ∃ k : ℤ, χ l = k) → χ ∘ₗ j = ν → coeff μ D f χ = 0 := by sorry

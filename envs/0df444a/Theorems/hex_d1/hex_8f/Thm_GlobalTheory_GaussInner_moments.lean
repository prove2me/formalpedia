-- Prove2me | Theorems.hex_d1.hex_8f.Thm_GlobalTheory_GaussInner_moments
-- name    : GlobalTheory.GaussInner.moments
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:42:29.667708+00:00
-- url     : https://prove2.me/theorems/d18f163c-79a2-5b08-aa24-8555bdc9c1b1
-- title:
--   Gauss Inner: moments
-- statement:
--   The Gauss Inner construction uses the moments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L199-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoeffXMulOfNotMem.lean#L199-L242

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Definitions.hex_c4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaussianVectorAnnihilatorEquations
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitDetOneSubConjTransposeMulContractions
import Definitions.hex_f2.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffXMulOfNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MvPowerSeries GlobalTheory.FockSeq
open GlobalTheory GlobalTheory.GaussInner
variable {σ : Type} [DecidableEq σ]
variable {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
variable [Fintype σ]

theorem GlobalTheory.GaussInner.moments : ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S T : Matrix σ σ ℂ) (x y : σ → ℂ) (E E' : MvPowerSeries σ ℂ), Summable (fun α : σ →₀ ℕ => (mfact α : ℝ) * ‖coeff α E‖ ^ 2) → Summable (fun α : σ →₀ ℕ => (mfact α : ℝ) * ‖coeff α E'‖ ^ 2) → (∀ l α, ((α l : ℂ) + 1) * coeff (α + Finsupp.single l 1) E = coeff α (x l • E + ∑ k, S l k • (X k * E))) → (∀ l α, ((α l : ℂ) + 1) * coeff (α + Finsupp.single l 1) E' = coeff α (y l • E' + ∑ k, T l k • (X k * E'))) → let f : ℝ → ℂ := fun s => ∑' α : σ →₀ ℕ, (s : ℂ) ^ α.degree * ((mfact α : ℂ) * coeff α E * coeff α E'); ContinuousOn f (Set.Icc 0 1) ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ (p q : σ → ℂ) (m n : Matrix σ σ ℂ), p = (t : ℂ) • (f t • y + T *ᵥ q) ∧ q = (t : ℂ) • (f t • x + S *ᵥ p) ∧ m = ((t : ℂ) * f t) • (1 : Matrix σ σ ℂ) + (t : ℂ) • vecMulVec y q + (t : ℂ) • (T * n) ∧ n = (t : ℂ) • vecMulVec x q + (t : ℂ) • (S * m) ∧ HasDerivAt f (f t * (x ⬝ᵥ y) + x ⬝ᵥ T *ᵥ q + y ⬝ᵥ S *ᵥ p + (S * m * Tᵀ).trace) t := by sorry

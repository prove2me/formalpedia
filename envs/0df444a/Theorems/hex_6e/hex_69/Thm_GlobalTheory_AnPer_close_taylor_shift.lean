-- Prove2me | Theorems.hex_6e.hex_69.Thm_GlobalTheory_AnPer_close_taylor_shift
-- name    : GlobalTheory.AnPer.close_taylor_shift
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:55:55.353104+00:00
-- url     : https://prove2.me/theorems/6e696a58-2ae7-5e0f-858c-501fb3c8fab1
-- title:
--   An Per: close taylor shift
-- statement:
--   The An Per construction uses the close taylor shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CloseTaylorShift.lean#L28-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CloseTaylorShift.lean#L28-L65

import Mathlib
import Definitions.hex_3a.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTaylorExpansionOrderOne
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_8f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyShiftMem
import Definitions.hex_33.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorPolynomialEvalAlgebraFormalProperties
import Definitions.hex_85.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorShear
import Definitions.hex_55.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorHolomorphicExtOfValues
import Definitions.hex_57.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorSubValueEqSumSqZeroVectorStatement
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CloseTaylorShift
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology TopologicalSpace TensorProduct
open GlobalTheory.AnPer GlobalTheory.PeriodFamily
open GlobalTheory GlobalTheory.AnPer

theorem GlobalTheory.AnPer.close_taylor_shift : ∀ {I : Type} [Fintype I] [DecidableEq I] {g : ℕ} {Λ : Type} [AddCommGroup Λ] {F : Fam I g Λ} {F₀ : Fam Empty g Λ} (K : Charts F) (K₀ : Charts F₀) {R : Type} [CommRing R] [Algebra ℂ R] (J : Ideal R) (N : ℕ), (∀ s : Fin (N + 1) → R, (∀ a, s a ∈ J) → ∏ a, s a = 0) → ∀ (r : ℕ) (m : Fin r → I → R), (∀ j i, m j i ∈ J) → (∀ j i i', m j i * m j i' = 0) → (∀ l z, F₀.τ l z = F.τ l 0) → ∀ (l : Λ) (k k' : K.K) (k₀ k₀' : K₀.K) (h : K.le l k' k) (h₀ : K₀.le l k₀' k₀), (∀ p ∈ K₀.W k₀', (((0 : I → ℂ), p.2) : Tot I g) ∈ K.W k') → ∀ (ρ : Hol (K.W k) →+* R ⊗[ℂ] Hol (K₀.W k₀)) (ρ' : Hol (K.W k') →+* R ⊗[ℂ] Hol (K₀.W k₀')), IsTay N (fun i ↦ ∑ j, m j i) ρ → IsTay N (fun i ↦ ∑ j, m j i) ρ' → Close (J.map (Algebra.TensorProduct.includeLeft : R →ₐ[ℂ] R ⊗[ℂ] Hol (K₀.W k₀'))) (ρ'.comp (Charts.sh h)) ((Algebra.TensorProduct.map (AlgHom.id ℂ R) (Charts.shA h₀)).toRingHom.comp ρ) := by sorry

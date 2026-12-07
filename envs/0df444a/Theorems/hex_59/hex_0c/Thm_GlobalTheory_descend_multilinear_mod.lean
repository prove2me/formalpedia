-- Prove2me | Theorems.hex_59.hex_0c.Thm_GlobalTheory_descend_multilinear_mod
-- name    : GlobalTheory.descend_multilinear_mod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:16:48.534571+00:00
-- url     : https://prove2.me/theorems/590ce468-789e-56be-9ad1-7c5b867b8781
-- title:
--   Global Theory: descend multilinear mod
-- statement:
--   The Global Theory construction uses the descend multilinear mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearQuotientFactorization.lean#L10-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultilinearQuotientFactorization.lean#L10-L81

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_0f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultilinearQuotientFactorization
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
open GlobalTheory

theorem GlobalTheory.descend_multilinear_mod : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A P₀ Q : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup P₀] [Module ℂ P₀] [AddCommGroup Q] [Module ℂ Q] (S P : ι → Type) [∀ i, AddCommGroup (S i)] [∀ i, Module ℂ (S i)] [∀ i, AddCommGroup (P i)] [∀ i, Module ℂ (P i)] (A₀ : Submodule ℂ A) (S₀ : ∀ i, Submodule ℂ (S i)) (NQ : Submodule ℂ Q) (p₀ : A →ₗ[ℂ] P₀) (p : ∀ i, S i →ₗ[ℂ] P i) (Ψ : A →ₗ[ℂ] MultilinearMap ℂ S Q), A₀.map p₀ = ⊤ → (∀ i, (S₀ i).map (p i) = ⊤) → (∀ a ∈ A₀, ∀ s : ∀ i, S i, (∀ i, s i ∈ S₀ i) → p₀ a = 0 → Ψ a s ∈ NQ) → (∀ a ∈ A₀, ∀ s : ∀ i, S i, (∀ i, s i ∈ S₀ i) → ∀ i, p i (s i) = 0 → Ψ a s ∈ NQ) → ∀ (m : ℕ) (a : Fin m → A) (s : Fin m → ∀ i, S i), (∀ k, a k ∈ A₀ ∧ ∀ i, s k i ∈ S₀ i) → ∑ k, p₀ (a k) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun i => p i (s k i)) = 0 → ∑ k, Ψ (a k) (s k) ∈ NQ := by sorry

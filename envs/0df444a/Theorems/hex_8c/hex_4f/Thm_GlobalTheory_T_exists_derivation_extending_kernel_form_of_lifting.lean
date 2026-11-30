-- Prove2me | Theorems.hex_8c.hex_4f.Thm_GlobalTheory_T_exists_derivation_extending_kernel_form_of_lifting
-- name    : GlobalTheory.T.exists_derivation_extending_kernel_form_of_lifting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:39.880743+00:00
-- url     : https://prove2.me/theorems/8c4f2ff1-b232-440c-8246-924af2079b47
-- title:
--   T: exists derivation extending kernel form of lifting
-- statement:
--   The T construction uses the exists derivation extending kernel form of lifting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationExtendingKernelFormOfLiftingStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDerivationExtendingKernelFormOfLiftingStatement.lean#L5-L6

import Mathlib
import Definitions.hex_2e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendingKernelFormOfLifting
import Mathlib
import Definitions.hex_18.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDerivationExtendingKernelFormOfLiftingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_derivation_extending_kernel_form_of_lifting : ∀ (A P R K : Type) [CommRing A] [CommRing P] [IsNoetherianRing P] [CommRing R] [Field K] [Algebra A P] [Algebra A R] [Algebra P R] [IsScalarTower A P R] [Algebra R K] [Algebra P K] [IsScalarTower P R K] [Algebra A K] [IsScalarTower A P K], Function.Surjective (algebraMap P R) → Function.Surjective (algebraMap R K) → (∀ (C C₀ : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [CommRing C₀] (π : C →+* C₀), Function.Surjective π → RingHom.ker π ^ 2 = ⊥ → ∀ (β : A →+* C) (φ₀ : R →+* C₀), φ₀.comp (algebraMap A R) = π.comp β → ∃ φ : R →+* C, π.comp φ = φ₀ ∧ φ.comp (algebraMap A R) = β) → ∀ ℓ : RingHom.ker (algebraMap P R) →ₗ[P] K, ∃ D : Derivation A P K, ∀ i : RingHom.ker (algebraMap P R), D i = ℓ i := by sorry

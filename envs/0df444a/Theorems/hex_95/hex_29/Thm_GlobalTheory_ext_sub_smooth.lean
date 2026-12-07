-- Prove2me | Theorems.hex_95.hex_29.Thm_GlobalTheory_ext_sub_smooth
-- name    : GlobalTheory.ext_sub_smooth
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:43.101192+00:00
-- url     : https://prove2.me/theorems/9529a4d6-a49c-5873-bf08-941ca058c9b9
-- title:
--   Global Theory: ext sub smooth
-- statement:
--   The Global Theory construction uses the ext sub smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictionSubmoduleFunctionalInjective.lean#L11-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictionSubmoduleFunctionalInjective.lean#L11-L124

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_80.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubquotientJacUIntertwining
import Definitions.hex_61.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictionSubmoduleFunctionalInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
noncomputable section
open GlobalTheory

theorem GlobalTheory.ext_sub_smooth : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n m : ℕ) (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin n) (X G₁ : Type) [AddCommGroup X] [Module ℂ X] [Group G₁]
    (π : Representation ℂ (GL (Fin n) k) X) (ι : GL (Fin m) k →* G₁), Function.Injective ι →
    ∀ (U M : Submodule ℂ X) (Λ : X →ₗ[ℂ] (G₁ → ℂ)), M ≤ U → (∀ g, ∀ φ ∈ U, π g φ ∈ U) → (∀ g, ∀ φ ∈ M, π g φ ∈ M) →
      (∀ φ ∈ U, IsOpen {g | π g φ = φ}) →
      (∀ φ ∈ M, ∀ u ∈ unipRad k e, Λ (π u φ) = Λ φ) →
      (∀ φ ∈ M, ∀ h, Λ (π (leviEmb k e (midIncl k m h)) φ) = rightReg ℂ G₁ ℂ (ι h) (Λ φ)) →
      ∃ Λ' : X →ₗ[ℂ] (G₁ → ℂ), (∀ φ ∈ M, Λ' φ = Λ φ) ∧ (∀ φ ∈ U, ∀ u ∈ unipRad k e, Λ' (π u φ) = Λ' φ) ∧
        ∀ φ ∈ U, ∀ h, Λ' (π (leviEmb k e (midIncl k m h)) φ) = rightReg ℂ G₁ ℂ (ι h) (Λ' φ) := by sorry

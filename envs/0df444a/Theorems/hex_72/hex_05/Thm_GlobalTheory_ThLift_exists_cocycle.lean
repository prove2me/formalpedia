-- Prove2me | Theorems.hex_72.hex_05.Thm_GlobalTheory_ThLift_exists_cocycle
-- name    : GlobalTheory.ThLift.exists_cocycle
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:47:33.607655+00:00
-- url     : https://prove2.me/theorems/720523dd-a98f-4616-a126-6ec2bf4ead10
-- title:
--   Th Lift: exists cocycle
-- statement:
--   The Th Lift construction uses the exists cocycle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L64-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L64-L133

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_d8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TowerUnitClassModPrimePowProperties
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsInvariantLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion GlobalTheory.Glue
open scoped MatrixGroups
open GlobalTheory GlobalTheory.ThLift

theorem GlobalTheory.ThLift.exists_cocycle {Ω K Γ : Type} [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K] [Group Γ]
    (ρ : Γ →* (K ≃ₐ[Ω] K)) (σ : K ≃ₐ[Ω] K) {m : ℕ} (hm : Odd m) {f k : K} (hf : f ≠ 0)
    (hh : ∀ γ : Γ, ∃ h : K, (∀ γ' : Γ, σ (ρ γ' h) = ρ γ' (σ h)) ∧ ρ γ f = f * h ^ m)
    (hc : ∀ γ : Γ, σ (ρ γ f) = ρ γ (σ f)) (hk : σ f * f = k ^ m) :
    ∃ c : Γ → K, (∀ γ, c γ ≠ 0) ∧ (∀ γ γ', c (γ * γ') = ρ γ (c γ') * c γ) ∧ (∀ γ, ρ γ f = f * c γ ^ m) ∧
      ∀ γ, ρ γ f = f → ρ γ k = k → c γ = 1 := by sorry

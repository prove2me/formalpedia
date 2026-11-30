-- Prove2me | Theorems.hex_70.hex_c3.Thm_GlobalTheory_ThLift_exists_invariant_rep
-- name    : GlobalTheory.ThLift.exists_invariant_rep
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:49:27.242646+00:00
-- url     : https://prove2.me/theorems/70c37917-28c3-52b9-8843-eb83ca2674e1
-- title:
--   Th Lift: exists invariant rep
-- statement:
--   The Th Lift construction uses the exists invariant rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L135-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsInvariantLift.lean#L135-L147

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

theorem GlobalTheory.ThLift.exists_invariant_rep (Ω K Γ : Type) [Field Ω] [IsAlgClosed Ω] [Field K] [Algebra Ω K] [Group Γ]
    (ρ : Γ →* (K ≃ₐ[Ω] K)) (Δ : Subgroup Γ) [Δ.FiniteIndex] (σ : K ≃ₐ[Ω] K) (m : ℕ) (hm : Odd m)
    (f : K) (hf : f ≠ 0) (hfΔ : ∀ δ ∈ Δ, ρ δ f = f)
    (hh : ∀ γ : Γ, ∃ h : K, (∀ δ ∈ Δ, ρ δ h = h) ∧ ρ γ f = f * h ^ m)
    (hc : ∀ x : K, (∀ δ ∈ Δ, ρ δ x = x) → ∀ γ : Γ, σ (ρ γ x) = ρ γ (σ x))
    (k : K) (hk : σ f * f = k ^ m) (Δ₂ : Subgroup Γ) [Δ₂.FiniteIndex] (hkΔ : ∀ δ ∈ Δ₂, ρ δ k = k) :
    ∃ u : K, u ≠ 0 ∧ ∀ γ : Γ, ρ γ (f * u ^ m) = f * u ^ m := by sorry

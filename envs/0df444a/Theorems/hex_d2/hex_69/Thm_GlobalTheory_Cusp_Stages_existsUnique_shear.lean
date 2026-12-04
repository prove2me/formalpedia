-- Prove2me | Theorems.hex_d2.hex_69.Thm_GlobalTheory_Cusp_Stages_existsUnique_shear
-- name    : GlobalTheory.Cusp.Stages.existsUnique_shear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:23:57.999575+00:00
-- url     : https://prove2.me/theorems/d269a707-64f6-5040-bfc7-1d6873e96f39
-- title:
--   Stages: exists Unique shear
-- statement:
--   The Stages construction uses the exists Unique shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L55-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MeasurePreservingConj.lean#L55-L66

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurePreservingConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Stages
variable {G : Type} [Group G] (Γ : Subgroup G) {N N' : Subgroup G}
variable {Γ} {hn : ∀ p ∈ N, ∀ n ∈ N', p * n * p⁻¹ ∈ N'}

theorem GlobalTheory.Cusp.Stages.existsUnique_shear (hle : N' ≤ N) {A : Set N'} {B : Set N}
    (hA : ∀ m : N', ∃! δ : Γ.subgroupOf N', (δ : N') * m ∈ A)
    (hB : ∀ n : N, ∃! γ : Γ.subgroupOf N, (γ : N) * n ∈ B) (z : N' × N) :
    ∃! p : pairs Γ hn, p • z ∈ (fun z : N' × N => (z.1, Subgroup.inclusion hle z.1 * z.2)) ⁻¹' (A⁻¹ ×ˢ B) := by sorry

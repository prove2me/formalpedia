-- Prove2me | Theorems.hex_86.hex_39.Thm_GlobalTheory_PermutationExistence_exists_perm
-- name    : GlobalTheory.PermutationExistence.exists_perm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T02:50:34.03044+00:00
-- url     : https://prove2.me/theorems/86391a6a-1313-4b67-bbc6-30494e464d6a
-- title:
--   Permutation Existence: exists perm
-- statement:
--   The Permutation Existence construction uses the exists perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsRest.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsRest.lean#L7-L37

import Mathlib
import Definitions.hex_28.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsRest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u_1 u_2
open GlobalTheory GlobalTheory.PermutationExistence

theorem GlobalTheory.PermutationExistence.exists_perm {G : Type u_1} {C : Type u_2} [Group G] [AddCommMonoid C]
    (H V : Subgroup G) (S : Finset G) (hS : ∀ s ∈ S, s ∈ H)
    (hT : ∀ h ∈ H, ∃! s : G, s ∈ S ∧ s⁻¹ * h ∈ V) (h : G) (hh : h ∈ H) :
    ∃ σ : G → G, (∀ s ∈ S, σ s ∈ S ∧ (σ s)⁻¹ * (h * s) ∈ V) ∧
      ∀ f : G → C, ∑ s ∈ S, f (σ s) = ∑ s ∈ S, f s := by sorry

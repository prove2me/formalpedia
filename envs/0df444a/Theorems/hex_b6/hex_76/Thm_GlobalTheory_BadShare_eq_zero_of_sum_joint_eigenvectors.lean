-- Prove2me | Theorems.hex_b6.hex_76.Thm_GlobalTheory_BadShare_eq_zero_of_sum_joint_eigenvectors
-- name    : GlobalTheory.BadShare.eq_zero_of_sum_joint_eigenvectors
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:52:49.564941+00:00
-- url     : https://prove2.me/theorems/b676d450-64ee-471a-a855-ab8f2416f77d
-- title:
--   Bad Share: eq zero of sum joint eigenvectors
-- statement:
--   The Bad Share construction uses the eq zero of sum joint eigenvectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RepresentationRootSubgroupExchange.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RepresentationRootSubgroupExchange.lean#L8-L18

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsMore
import Definitions.hex_c1.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare

theorem GlobalTheory.BadShare.eq_zero_of_sum_joint_eigenvectors {ι κ M : Type} [AddCommGroup M] [Module ℂ M]
    (T : κ → M →ₗ[ℂ] M) (l : ι → κ → ℂ) (hl : ∀ i j, i ≠ j → ∃ k, l i k ≠ l j k)
    (s : Finset ι) : ∀ u : ι → M, (∀ i k, T k (u i) = l i k • u i) → ∑ i ∈ s, u i = 0 →
      ∀ i ∈ s, u i = 0 := by sorry

-- Prove2me | Theorems.hex_b2.hex_78.Thm_GlobalTheory_MembershipOfSum_mem_of_sum_mem
-- name    : GlobalTheory.MembershipOfSum.mem_of_sum_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T03:53:18.211731+00:00
-- url     : https://prove2.me/theorems/b278e1a2-9ff3-42ba-9099-dca9a1f93c4a
-- title:
--   Membership Of Sum: mem of sum mem
-- statement:
--   The Membership Of Sum construction uses the mem of sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfSumMem.lean#L5-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOfSumMem.lean#L5-L41

import Mathlib
import Definitions.hex_42.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOfSumMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MembershipOfSum

theorem GlobalTheory.MembershipOfSum.mem_of_sum_mem {k : Type} [Field k] {H : Type 1} [AddCommGroup H] [Module k H]
    {O : Type} [CommRing O] (ρ : O →+* Module.End k H) (F : Submodule k H)
    (hF : ∀ (c : O), ∀ x ∈ F, ρ c x ∈ F) {a : ℕ} (χ : Fin a → O → k)
    (hχ : ∀ (i j : Fin a), i ≠ j → ∃ (c : O), χ i c ≠ χ j c) (S : Finset (Fin a))
    (u : Fin a → H) (hu : ∀ i ∈ S, ∀ (c : O), ρ c (u i) - χ i c • u i ∈ F)
    (hs : ∑ i ∈ S, u i ∈ F) : ∀ i ∈ S, u i ∈ F := by sorry

-- Prove2me | Theorems.hex_d6.hex_3b.Thm_GlobalTheory_ComplexValueBound_main
-- name    : GlobalTheory.ComplexValueBound.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:25:29.271504+00:00
-- url     : https://prove2.me/theorems/d63b795c-7835-4c10-acbf-b88987bda2d8
-- title:
--   Complex Value Bound: main
-- statement:
--   The Complex Value Bound construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImportsMore.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ImportsMore.lean#L7-L38

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ImportsMore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ComplexValueBound
open Finset

theorem GlobalTheory.ComplexValueBound.main : ∀ {ι κ M : Type} [inst : AddCommGroup M] [inst_1 : Module ℂ M] (T : κ → M →ₗ[ℂ] M) (l : ι → κ → ℂ), (∀ (i j : ι), i ≠ j → ∃ (k : κ), l i k ≠ l j k) → ∀ (s : Finset ι) (u : ι → M), (∀ (i : ι) (k : κ), (T k : M → M) (u i) = l i k • u i) → ∑ i ∈ s, u i = (0 : M) → ∀ i ∈ s, u i = (0 : M) := by sorry

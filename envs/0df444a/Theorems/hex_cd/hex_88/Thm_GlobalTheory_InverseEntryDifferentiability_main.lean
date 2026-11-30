-- Prove2me | Theorems.hex_cd.hex_88.Thm_GlobalTheory_InverseEntryDifferentiability_main
-- name    : GlobalTheory.InverseEntryDifferentiability.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:50:54.398837+00:00
-- url     : https://prove2.me/theorems/cd883f47-a3f3-598a-8acf-f0222215819f
-- title:
--   Inverse Entry Differentiability: main
-- statement:
--   The Inverse Entry Differentiability construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L54-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L54-L59

import Mathlib
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.InverseEntryDifferentiability
open Matrix

theorem GlobalTheory.InverseEntryDifferentiability.main : ∀ {F : Type} [inst : NormedAddCommGroup F] [inst_1 : NormedSpace ℂ F] {n : Type}
    [inst_2 : Fintype n] [inst_3 : DecidableEq n] (f : F → Matrix n n ℂ) (x : F),
    (∀ (i j : n), DifferentiableAt ℂ (fun (y : F) ↦ f y i j) x) → IsUnit (f x) →
    ∀ (i j : n), DifferentiableAt ℂ (fun (y : F) ↦ (f y)⁻¹ i j) x := by sorry

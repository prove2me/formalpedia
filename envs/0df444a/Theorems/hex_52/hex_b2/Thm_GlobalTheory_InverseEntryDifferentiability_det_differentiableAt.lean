-- Prove2me | Theorems.hex_52.hex_b2.Thm_GlobalTheory_InverseEntryDifferentiability_det_differentiableAt
-- name    : GlobalTheory.InverseEntryDifferentiability.det_differentiableAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:32:33.980401+00:00
-- url     : https://prove2.me/theorems/52b2b846-6eb5-408d-8197-5e9c7f6114eb
-- title:
--   Inverse Entry Differentiability: det differentiable At
-- statement:
--   The Inverse Entry Differentiability construction uses the det differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L18-L26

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

theorem GlobalTheory.InverseEntryDifferentiability.det_differentiableAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {n : Type} [Fintype n] [DecidableEq n] (g : F → Matrix n n ℂ) (x : F)
    (hg : ∀ i j : n, DifferentiableAt ℂ (fun y : F => g y i j) x) :
    DifferentiableAt ℂ (fun y : F => (g y).det) x := by sorry

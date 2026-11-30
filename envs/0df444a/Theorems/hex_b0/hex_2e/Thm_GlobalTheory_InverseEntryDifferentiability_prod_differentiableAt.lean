-- Prove2me | Theorems.hex_b0.hex_2e.Thm_GlobalTheory_InverseEntryDifferentiability_prod_differentiableAt
-- name    : GlobalTheory.InverseEntryDifferentiability.prod_differentiableAt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:42:57.924819+00:00
-- url     : https://prove2.me/theorems/b02e6f8f-c364-5058-bfdc-6744e6557808
-- title:
--   Inverse Entry Differentiability: prod differentiable At
-- statement:
--   The Inverse Entry Differentiability construction uses the prod differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvEntryDifferentiableAt.lean#L7-L16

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

theorem GlobalTheory.InverseEntryDifferentiability.prod_differentiableAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {ι : Type} [DecidableEq ι] (h : ι → F → ℂ) (x : F) (s : Finset ι)
    (hh : ∀ i ∈ s, DifferentiableAt ℂ (h i) x) :
    DifferentiableAt ℂ (fun y : F => ∏ i ∈ s, h i y) x := by sorry

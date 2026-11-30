-- Prove2me | Theorems.hex_c5.hex_e4.Thm_GlobalTheory_differentiableAt_det_of_entries
-- name    : GlobalTheory.differentiableAt_det_of_entries
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-24T22:16:11.032423+00:00
-- url     : https://prove2.me/theorems/c5e456d4-5b97-416b-9535-206aa51232ad
-- title:
--   Global Theory: differentiable At det of entries
-- statement:
--   The Global Theory construction uses the differentiable At det of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/DifferentiableOnCoordOfLinearIndependent.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/DifferentiableOnCoordOfLinearIndependent.lean#L7-L13

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableOnCoordOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Filter Topology

theorem GlobalTheory.differentiableAt_det_of_entries {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [Fintype I] [DecidableEq I] (A : E → Matrix I I ℂ) (x : E)
    (h : ∀ i j, DifferentiableAt ℂ (fun e => A e i j) x) :
    DifferentiableAt ℂ (fun e => (A e).det) x := by sorry

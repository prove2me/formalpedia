-- Prove2me | Theorems.hex_be.hex_5b.Thm_GlobalTheory_HoloNormed_differentiableOn_fderiv
-- name    : GlobalTheory.HoloNormed.differentiableOn_fderiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:41:43.44891+00:00
-- url     : https://prove2.me/theorems/be5b4ef8-cf6f-461a-919e-b2a472c9b0bc
-- title:
--   Holo Normed: differentiable On fderiv
-- statement:
--   The Holo Normed construction uses the differentiable On fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFderiv.lean#L9-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableOnFderiv.lean#L9-L47

import Mathlib
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_dd.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFderiv
import Theorems.hex_83.hex_ca.Thm_GlobalTheory_SCV_differentiableOn_fderiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Set Filter
open scoped Topology ContDiff
open GlobalTheory GlobalTheory.HoloNormed

theorem GlobalTheory.HoloNormed.differentiableOn_fderiv {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {f : E → V} {U : Set E} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : DifferentiableOn ℂ (fderiv ℂ f) U := by sorry

-- Prove2me | Theorems.hex_58.hex_5e.Thm_GlobalTheory_PartialDetSmooth_contDiff_clm_det
-- name    : GlobalTheory.PartialDetSmooth.contDiff_clm_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T00:33:26.865515+00:00
-- url     : https://prove2.me/theorems/585ec2de-fc1e-511f-a810-206a3746a759
-- title:
--   Partial Det Smooth: cont Diff clm det
-- statement:
--   The Partial Det Smooth construction uses the cont Diff clm det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFderivDet.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFderivDet.lean#L8-L31

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_76.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFderivDet
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
open GlobalTheory GlobalTheory.PartialDetSmooth

theorem GlobalTheory.PartialDetSmooth.contDiff_clm_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ContDiff ℝ ∞ (fun f : E →L[ℝ] E => f.det) := by sorry

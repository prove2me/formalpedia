-- Prove2me | Theorems.hex_bf.hex_59.Thm_GlobalTheory_HSAmp_volume_sumSq_ball_pos_lt_top
-- name    : GlobalTheory.HSAmp.volume_sumSq_ball_pos_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:06:34.460575+00:00
-- url     : https://prove2.me/theorems/bf59cdd5-e96d-5ec0-9fde-18b92dbe6a1a
-- title:
--   HSAmp: volume sum Sq ball pos lt top
-- statement:
--   The HSAmp construction uses the volume sum Sq ball pos lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeSumSqBallPosLtTop.lean#L32-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeSumSqBallPosLtTop.lean#L32-L48

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_9c.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeSumSqBallPosLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix MatrixOrder
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.volume_sumSq_ball_pos_lt_top (ι : Type) [Fintype ι] :
    0 < volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} ∧ volume {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} < ⊤ := by sorry

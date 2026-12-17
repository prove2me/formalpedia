-- Prove2me | Theorems.hex_4f.hex_cd.Thm_GlobalTheory_HSAmp_sumSq_ball_eq_smul
-- name    : GlobalTheory.HSAmp.sumSq_ball_eq_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:13:56.403511+00:00
-- url     : https://prove2.me/theorems/4fcdd168-ee44-53ea-838e-f51b2ad9cbdd
-- title:
--   HSAmp: sum Sq ball eq smul
-- statement:
--   The HSAmp construction uses the sum Sq ball eq smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeSumSqBallPosLtTop.lean#L8-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VolumeSumSqBallPosLtTop.lean#L8-L30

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

theorem GlobalTheory.HSAmp.sumSq_ball_eq_smul (ι : Type) [Fintype ι] (R : ℝ) (hR : 0 ≤ R) :
    {x : ι → ℝ | ∑ i, x i ^ 2 ≤ R ^ 2} = (fun x => R • x) '' {x : ι → ℝ | ∑ i, x i ^ 2 ≤ 1} := by sorry

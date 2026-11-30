-- Prove2me | Theorems.hex_7a.hex_73.Thm_GlobalTheory_LogDisc_integrableOn_and_setIntegral_posNegLogNormSq_ball_le
-- name    : GlobalTheory.LogDisc.integrableOn_and_setIntegral_posNegLogNormSq_ball_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:07:32.795282+00:00
-- url     : https://prove2.me/theorems/7a736d76-ef4c-4418-bed4-680e01737a71
-- title:
--   Log Disc: integrable On and set Integral pos Neg Log Norm Sq ball le
-- statement:
--   The Log Disc construction uses the integrable On and set Integral pos Neg Log Norm Sq ball le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularityBallIntegralBound.lean#L95-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularityBallIntegralBound.lean#L95-L162

import Mathlib
import Definitions.hex_96.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogSingularityBallIntegralBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.LogDisc
open Real Set
open scoped ENNReal

theorem GlobalTheory.LogDisc.integrableOn_and_setIntegral_posNegLogNormSq_ball_le :
    ∀ (b : ℂ) (R : ℝ), 0 < R → R ≤ 1 →
      MeasureTheory.IntegrableOn (fun x : ℂ => max 0 (-Real.log (‖x‖ ^ 2))) (Metric.ball b R) ∧
      ∫ x in Metric.ball b R, max 0 (-Real.log (‖x‖ ^ 2)) ≤
        Real.pi * R ^ 2 * (1 - 2 * Real.log (R ^ 2)) := by sorry

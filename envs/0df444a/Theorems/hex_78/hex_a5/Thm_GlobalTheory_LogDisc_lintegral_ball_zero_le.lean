-- Prove2me | Theorems.hex_78.hex_a5.Thm_GlobalTheory_LogDisc_lintegral_ball_zero_le
-- name    : GlobalTheory.LogDisc.lintegral_ball_zero_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:45:42.220819+00:00
-- url     : https://prove2.me/theorems/78a5ab73-d0ff-44ac-8380-50aff8877d17
-- title:
--   Log Disc: lintegral ball zero le
-- statement:
--   The Log Disc construction uses the lintegral ball zero le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularityBallIntegralBound.lean#L31-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogSingularityBallIntegralBound.lean#L31-L93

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

theorem GlobalTheory.LogDisc.lintegral_ball_zero_le {R : ℝ} (hR0 : 0 < R) (hR1 : R ≤ 1) :
    ∫⁻ x in Metric.ball (0:ℂ) R, ENNReal.ofReal (max 0 (-Real.log (‖x‖ ^ 2))) ≤
      ENNReal.ofReal (Real.pi * R ^ 2 * (1 - 2 * Real.log R)) := by sorry

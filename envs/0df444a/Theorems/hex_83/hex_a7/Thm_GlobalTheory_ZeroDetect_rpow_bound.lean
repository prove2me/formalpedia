-- Prove2me | Theorems.hex_83.hex_a7.Thm_GlobalTheory_ZeroDetect_rpow_bound
-- name    : GlobalTheory.ZeroDetect.rpow_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:30.271044+00:00
-- url     : https://prove2.me/theorems/83a762fb-f424-511b-b352-72bfe825db89
-- title:
--   Zero Detect: rpow bound
-- statement:
--   The Zero Detect construction uses the rpow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumTruncConv.lean#L74-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/SumTruncConv.lean#L74-L104

import Mathlib
import Definitions.hex_4a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LFunctionEqTsumOfOneLt
import Definitions.hex_a7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SumTruncConv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.ZeroDetect
open Complex DirichletCharacter ArithmeticFunction MeasureTheory

theorem GlobalTheory.ZeroDetect.rpow_bound {Q y σ : ℝ} (hQ : 1024 ≤ Q) (hy : Q ^ 6 ≤ 2 * y)
    (hσ : 11 / 12 ≤ σ) :
    y ^ (-σ) ≤ (16 * Q ^ 5)⁻¹ := by sorry

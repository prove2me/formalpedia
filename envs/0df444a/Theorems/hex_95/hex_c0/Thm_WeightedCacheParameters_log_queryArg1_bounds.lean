-- Prove2me | Theorems.hex_95.hex_c0.Thm_WeightedCacheParameters_log_queryArg1_bounds
-- name    : WeightedCacheParameters.log_queryArg1_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:55:25.534269+00:00
-- url     : https://prove2.me/theorems/95c0c2f6-f9ce-4f3b-9f65-b3674ab35d40
-- title:
--   Weighted Cache Parameters: log query Arg1 bounds
-- statement:
--   The Weighted Cache Parameters construction uses the log query Arg1 bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Parameters.lean#L304-L310
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Parameters.lean#L304-L310

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_5e.hex_37.Def_Submission_Weighted_Parameters
set_option autoImplicit false
noncomputable section
open WeightedCacheParameters
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2048

theorem WeightedCacheParameters.log_queryArg1_bounds :
    (36293388703209917 / 500000000000000000 : ℝ) ≤ Real.log queryArg1 ∧ Real.log queryArg1 ≤ (72586777406419837 / 1000000000000000000 : ℝ) := by sorry

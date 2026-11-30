-- Prove2me | Theorems.hex_85.hex_79.Thm_WeightedCacheParameters_log_queryArg1_upper_bounds
-- name    : WeightedCacheParameters.log_queryArg1_upper_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:55:24.840718+00:00
-- url     : https://prove2.me/theorems/85793c08-a0d5-485d-a85e-da7f054c9bfd
-- title:
--   Weighted Cache Parameters: log query Arg1 upper bounds
-- statement:
--   The Weighted Cache Parameters construction uses the log query Arg1 upper bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Parameters.lean#L295-L302
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Parameters.lean#L295-L302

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

theorem WeightedCacheParameters.log_queryArg1_upper_bounds :
    (14517355481283967 / 200000000000000000 : ℝ) ≤ Real.log ((1075286112581657871 / 1000000000000000000 : ℝ)) ∧ Real.log ((1075286112581657871 / 1000000000000000000 : ℝ)) ≤ (72586777406419837 / 1000000000000000000 : ℝ) := by sorry

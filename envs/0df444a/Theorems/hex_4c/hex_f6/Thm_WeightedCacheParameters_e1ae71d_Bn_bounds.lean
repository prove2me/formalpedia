-- Prove2me | Theorems.hex_4c.hex_f6.Thm_WeightedCacheParameters_e1ae71d_Bn_bounds
-- name    : WeightedCacheParameters_e1ae71d.Bn_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-04T10:05:22.671203+00:00
-- url     : https://prove2.me/theorems/4cf61db7-ce53-4efe-923c-90199a3fe0b6
-- title:
--   Bn_bounds
-- statement:
--   Refined weighted-cache 3SUM lemma. Its formal statement preserves the complete source hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Parameters.lean#L387-L391
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/Parameters.lean#L387-L391

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_1f.hex_ac.Def_Submission_Weighted_Parameters_w3sum_e1ae71d
set_option autoImplicit false
noncomputable section
open WeightedCacheParameters_e1ae71d
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

theorem WeightedCacheParameters_e1ae71d.Bn_bounds : (542055703071795107 / 1000000000000000000 : ℝ) ≤ Bn ∧ Bn ≤ (542055703071795947 / 1000000000000000000 : ℝ) := by sorry

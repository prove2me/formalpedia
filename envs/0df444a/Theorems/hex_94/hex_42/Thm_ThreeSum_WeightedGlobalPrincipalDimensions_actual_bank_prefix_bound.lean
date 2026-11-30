-- Prove2me | Theorems.hex_94.hex_42.Thm_ThreeSum_WeightedGlobalPrincipalDimensions_actual_bank_prefix_bound
-- name    : ThreeSum.WeightedGlobalPrincipalDimensions.actual_bank_prefix_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:58:00.793536+00:00
-- url     : https://prove2.me/theorems/9442d5f7-bf22-4b00-bc74-12bdf5585ae0
-- title:
--   Weighted Global Principal Dimensions: actual bank prefix bound
-- statement:
--   The Weighted Global Principal Dimensions construction uses the actual bank prefix bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryPrincipalDimensions.lean#L85-L96
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryPrincipalDimensions.lean#L85-L96

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_bf.hex_b2.Def_Submission_Weighted_Global_TernaryFiniteLedger
import Definitions.hex_ca.hex_a7.Def_Submission_Weighted_Global_TernaryPrincipalDimensions
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalPrincipalDimensions
open Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalDimensionBounds
open WeightedGlobalCoverScale WeightedGlobalLocalParameters WeightedGlobalFiniteLedger

theorem ThreeSum.WeightedGlobalPrincipalDimensions.actual_bank_prefix_bound {m n j : ℕ} (hm : 0 < m) (hn : 1 < n)
    (hj : j ≤ radixLength m n) :
    (bankSize m j : ℝ) ≤ Real.exp ((fixedLength m : ℝ)*Real.log 2*bankEntropy)*
      (n : ℝ)^bankCharge m := by sorry

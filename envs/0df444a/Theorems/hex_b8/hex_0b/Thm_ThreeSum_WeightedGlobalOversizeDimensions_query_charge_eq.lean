-- Prove2me | Theorems.hex_b8.hex_0b.Thm_ThreeSum_WeightedGlobalOversizeDimensions_query_charge_eq
-- name    : ThreeSum.WeightedGlobalOversizeDimensions.query_charge_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:17:58.354437+00:00
-- url     : https://prove2.me/theorems/b80ba114-6c40-4721-8a5b-56ac28ef0e4f
-- title:
--   Weighted Global Oversize Dimensions: query charge eq
-- statement:
--   The Weighted Global Oversize Dimensions construction uses the query charge eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeDimensions.lean#L22-L29
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeDimensions.lean#L22-L29

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_cf.hex_cc.Def_Submission_Weighted_Global_TernaryOversizeOverhead
import Definitions.hex_ff.hex_f2.Def_Submission_Weighted_Global_TernaryOversizeDimensions
import Theorems.hex_08.hex_90.Thm_ThreeSum_WeightedGlobalPrincipalDimensions_query_charge_eq

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalOversizeDimensions
open Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open WeightedGlobalLocalParameters WeightedGlobalOversizePrime WeightedGlobalOversizeRates
open WeightedGlobalPrincipalDimensions WeightedGlobalDimensionBounds TernaryJointType

theorem ThreeSum.WeightedGlobalOversizeDimensions.query_charge_eq {K m : ℕ} (hm : 0 < m) :
    1+2*querySlope K m/Real.log (outputSize m : ℝ)=WeightedGlobalOversizeRates.queryCharge K m := by sorry

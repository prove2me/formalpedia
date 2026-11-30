-- Prove2me | Theorems.hex_84.hex_1f.Thm_ThreeSum_ReportingHostSuffixCosts_block_setup_time_le_layer
-- name    : ThreeSum.ReportingHostSuffixCosts.block_setup_time_le_layer
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:36:53.593207+00:00
-- url     : https://prove2.me/theorems/841f5d53-f3cd-4d3a-b625-b368ef61414c
-- title:
--   Reporting Host Suffix Costs: block setup time le layer
-- statement:
--   The Reporting Host Suffix Costs construction uses the block setup time le layer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ReportingHostSuffixCosts.lean#L61-L72
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/ReportingHostSuffixCosts.lean#L61-L72

import Definitions.hex_2a.hex_9e.Def_Submission_ThreeSum_LightReportingSuffixSetup
import Definitions.hex_32.hex_b9.Def_Submission_ThreeSum_ReportingHostSuffixCosts
set_option autoImplicit false
open ThreeSum ThreeSum.ReportingHostSuffixCosts
open ThreeSum.SubsetAddress ThreeSum.LightBlockQuery ThreeSum.BlockIndexedQuery
open scoped BigOperators

theorem ThreeSum.ReportingHostSuffixCosts.block_setup_time_le_layer {h J k cut : ℕ} (hk : k ≤ J)
    (hcut : cut ≤ residualSize h J k) :
    LightReportingSuffixSetup.time (width h J) (suffixStage J (512*h) k) cut (k*(512*h)) ≤
      40000*(width h J+1)^5*(256*residualSize h J k).choose cut := by sorry

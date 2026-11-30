-- Prove2me | Theorems.hex_a1.hex_02.Thm_ThreeSum_SharedReportingCosts_time_le_boxes_w3sum_ac885d1
-- name    : ThreeSum.SharedReportingCosts.time_le_boxes_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:19:54.50819+00:00
-- url     : https://prove2.me/theorems/a1023773-425c-4b12-96a3-f88bb5f0115c
-- title:
--   Shared Reporting Costs: time le boxes
-- statement:
--   Every operation in the closed52-procedure constructor is included.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SharedReportingCosts.lean#L62-L108
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SharedReportingCosts.lean#L62-L108

import Definitions.hex_51.hex_06.Def_Submission_ThreeSum_LightReportingCatalogIndex
import Definitions.hex_1c.hex_c4.Def_Submission_ThreeSum_ReportingHostCatalogCosts
import Definitions.hex_68.hex_30.Def_Submission_ThreeSum_ReportingHostCatalogIndexCosts
import Definitions.hex_5d.hex_cf.Def_Submission_ThreeSum_LightScales
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_52.hex_b3.Def_Submission_ThreeSum_SharedReportingCosts
set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingCosts
open Scales CostLedger ReportingHostPrefixCatalog
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000

theorem ThreeSum.SharedReportingCosts.time_le_boxes_w3sum_ac885d1 {n k : ℕ} (hk : k ≤ blocks n) :
    time n k ≤ overhead n*prefixBoxes n k := by sorry

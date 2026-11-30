-- Prove2me | Theorems.hex_50.hex_27.Thm_ThreeSum_LightSharedReportingPair_program_length
-- name    : ThreeSum.LightSharedReportingPair.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:59:32.164369+00:00
-- url     : https://prove2.me/theorems/50271f06-1f6c-49a5-95ae-1b03a343c823
-- title:
--   Light Shared Reporting Pair: program length
-- statement:
--   The Light Shared Reporting Pair construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSharedReportingPair.lean#L24-L24
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSharedReportingPair.lean#L24-L24

import Definitions.hex_5a.hex_c3.Def_Submission_ThreeSum_LightSharedReportingLevels
import Definitions.hex_28.hex_92.Def_Submission_ThreeSum_SharedReportingBankSourceBounds
import Definitions.hex_9a.hex_10.Def_Submission_ThreeSum_LightSharedReportingPair
import Theorems.hex_92.hex_1d.Thm_ThreeSum_LightBlockSourceBatchProgram_program_length
import Theorems.hex_5c.hex_15.Thm_ThreeSum_LightBlockSourceCatalogProgram_program_length
import Theorems.hex_b1.hex_1e.Thm_ThreeSum_LightBlockSourceRetainedProgram_program_length
import Theorems.hex_36.hex_e5.Thm_ThreeSum_LightSharedReportingCell_program_length
import Theorems.hex_6b.hex_e6.Thm_ThreeSum_LightSharedReportingEntry_program_length
import Theorems.hex_6d.hex_c0.Thm_ThreeSum_LightSharedReportingLevels_program_length
import Theorems.hex_21.hex_99.Thm_ThreeSum_LightSourceBucketOriginal_program_length
import Theorems.hex_1a.hex_69.Thm_ThreeSum_LightSourceOccurrenceArray_program_length
import Theorems.hex_17.hex_fc.Thm_ThreeSum_LightSourceRetainedStages_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightSharedReportingPair
open Light GlobalEncoding BlockIndexedQuery BlockSourceOccurrenceOrder
open SharedReportingBankLayout SharedReportingBankLevels SharedReportingBankSources
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000

theorem ThreeSum.LightSharedReportingPair.program_length : program.length=66 := by sorry

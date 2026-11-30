-- Prove2me | Theorems.hex_4e.hex_5b.Thm_ThreeSum_LightBlockSourceBatchProgram_time_bound_w3sum_ac885d1
-- name    : ThreeSum.LightBlockSourceBatchProgram.time_bound_w3sum_ac885d1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:40:45.941821+00:00
-- url     : https://prove2.me/theorems/4e5be360-c3c3-4a3d-a4d0-7affa88e00e6
-- title:
--   Light Block Source Batch Program: time bound
-- statement:
--   The Light Block Source Batch Program construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBlockSourceBatchProgram.lean#L36-L58
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightBlockSourceBatchProgram.lean#L36-L58

import Definitions.hex_73.hex_0b.Def_Submission_ThreeSum_LightBlockSourceBatch
import Definitions.hex_b5.hex_32.Def_Submission_ThreeSum_LightBlockSourceRetainedProgram
import Definitions.hex_14.hex_70.Def_Submission_ThreeSum_LightBlockSourceBatchProgram
import Theorems.hex_22.hex_7a.Thm_ThreeSum_LightBlockCoefficients_time_bound
import Theorems.hex_33.hex_8a.Thm_ThreeSum_LightBlockSourceHashes_time_bound
import Theorems.hex_fb.hex_8c.Thm_ThreeSum_LightBlockSourceRetainedProgram_time_bound
import Definitions.hex_78.hex_36.Def_WeightedCache3SUM_Alias_395153661a990775
import Theorems.hex_0f.hex_f4.Thm_ThreeSum_LightBoxSum_time_bound
import Theorems.hex_e2.hex_1e.Thm_ThreeSum_LightCanonicalBoxSum_time_bound
import Theorems.hex_2a.hex_16.Thm_ThreeSum_LightDownsetAddress_time_bound
import Definitions.hex_38.hex_3d.Def_WeightedCache3SUM_Alias_432686f9c1a6224e
import Definitions.hex_82.hex_10.Def_WeightedCache3SUM_Alias_f1b1ba0c94539568
import Theorems.hex_4a.hex_19.Thm_ThreeSum_LightDownsetSize_time_bound
import Theorems.hex_3b.hex_72.Thm_ThreeSum_LightExplicitSum_time_bound
import Theorems.hex_3e.hex_03.Thm_ThreeSum_LightLeafSum_time_bound
import Theorems.hex_dc.hex_c7.Thm_ThreeSum_LightLocalCoverRow_time_bound
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_f7.hex_16.Thm_ThreeSum_LightMaskHashes_time_bound
import Theorems.hex_2d.hex_d5.Thm_ThreeSum_LightMaskMinimum_time_bound
import Theorems.hex_d0.hex_31.Thm_ThreeSum_LightMaskUnion_time_bound
import Theorems.hex_de.hex_9c.Thm_ThreeSum_LightPairFlags_time_bound
import Theorems.hex_d8.hex_aa.Thm_ThreeSum_LightQueryBox_time_bound
import Theorems.hex_ee.hex_c0.Thm_ThreeSum_LightQueryEnumeration_time_bound
import Theorems.hex_23.hex_6d.Thm_ThreeSum_LightQueryWeights_time_bound
import Theorems.hex_3a.hex_d5.Thm_ThreeSum_LightReportingSuffixBatch_time_bound
import Theorems.hex_9c.hex_68.Thm_ThreeSum_LightReportingSuffixCell_time_bound
import Theorems.hex_ce.hex_1a.Thm_ThreeSum_LightReportingSuffixSetup_time_bound
import Definitions.hex_b5.hex_0c.Def_WeightedCache3SUM_Alias_306830be6786141e
import Theorems.hex_15.hex_52.Thm_ThreeSum_LightResidueHistogram_time_bound
import Theorems.hex_0d.hex_d8.Thm_ThreeSum_LightSignedBoxSetup_time_bound
import Theorems.hex_4c.hex_d6.Thm_ThreeSum_LightSignedLeafBatch_time_bound
import Theorems.hex_54.hex_a4.Thm_ThreeSum_LightSignedLeafCell_time_bound
import Theorems.hex_6b.hex_a6.Thm_ThreeSum_LightSignedLeafGeneral_time_bound
import Theorems.hex_58.hex_e9.Thm_ThreeSum_LightSignedLeafTable_time_bound
import Theorems.hex_9a.hex_51.Thm_ThreeSum_LightSignedLeaf_time_bound
import Theorems.hex_80.hex_d3.Thm_ThreeSum_LightSmallDivide_time_bound
import Theorems.hex_cd.hex_31.Thm_ThreeSum_LightSourceBuild_time_bound
import Theorems.hex_22.hex_4d.Thm_ThreeSum_LightSourceFlagArray_time_bound
import Theorems.hex_da.hex_e8.Thm_ThreeSum_LightSourceGather_time_bound
import Theorems.hex_62.hex_1f.Thm_ThreeSum_LightSourceHistogram_time_bound
import Theorems.hex_a4.hex_c5.Thm_ThreeSum_LightSourceMaskFlags_time_bound
import Theorems.hex_e5.hex_00.Thm_ThreeSum_LightSourcePreparation_time_bound
import Theorems.hex_d7.hex_65.Thm_ThreeSum_LightSourceResidues_time_bound
import Theorems.hex_24.hex_e2.Thm_ThreeSum_LightSourceRetainedStages_time_bound
import Theorems.hex_6b.hex_5a.Thm_ThreeSum_LightSourceRowFlag_time_bound
import Theorems.hex_49.hex_a4.Thm_ThreeSum_LightSourceStages_time_bound
import Theorems.hex_0e.hex_aa.Thm_ThreeSum_LightSourceTrim_time_bound
import Theorems.hex_bd.hex_b4.Thm_ThreeSum_LightSparseQuery_time_bound
import Theorems.hex_64.hex_5b.Thm_ThreeSum_LightStageLookup_time_bound
import Theorems.hex_12.hex_46.Thm_ThreeSum_LightSubsetEnumerationSetup_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_aa.hex_56.Thm_ThreeSum_LightSubsetSetup_time_bound
import Theorems.hex_9e.hex_4a.Thm_ThreeSum_LightWeightDecode_time_bound
import Theorems.hex_7e.hex_b4.Thm_ThreeSum_LightZetaBatch_time_bound
import Theorems.hex_7a.hex_d1.Thm_ThreeSum_LightZetaCell_time_bound
import Definitions.hex_9d.hex_6e.Def_WeightedCache3SUM_Alias_223d9caf4e7f660b
import Definitions.hex_2f.hex_5f.Def_WeightedCache3SUM_Alias_c2a1891cab57c5b2

set_option autoImplicit false
open ThreeSum ThreeSum.LightBlockSourceBatchProgram
open Light SubsetAddress
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem ThreeSum.LightBlockSourceBatchProgram.time_bound_w3sum_ac885d1 {count h J cut : ℕ} (hcut : cut ≤ J*(512*h)) :
    LightBlockSourceBatch.time count h J cut ≤
      (count+1)*(LightBlockSourceRetainedProgram.factor h J+720)*(downsetCap (J*(512*h)) cut+1) := by sorry

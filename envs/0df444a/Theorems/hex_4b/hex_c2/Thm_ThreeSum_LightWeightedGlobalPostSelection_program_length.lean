-- Prove2me | Theorems.hex_4b.hex_c2.Thm_ThreeSum_LightWeightedGlobalPostSelection_program_length
-- name    : ThreeSum.LightWeightedGlobalPostSelection.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:16:58.189553+00:00
-- url     : https://prove2.me/theorems/4bc23865-d529-47f1-a158-b4f9843f435b
-- title:
--   Light Weighted Global Post Selection: program length
-- statement:
--   The Light Weighted Global Post Selection construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPostSelectionClosed.lean#L47-L49
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryPostSelectionClosed.lean#L47-L49

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_b3.hex_fa.Def_Submission_Weighted_Global_LightTernaryPostSelection
import Definitions.hex_9b.hex_55.Def_Submission_Weighted_Global_LightTernaryPostSelectionClosed
import Theorems.hex_3a.hex_27.Thm_ThreeSum_LightOriginalCollisionCleanup_program_length
import Theorems.hex_aa.hex_31.Thm_ThreeSum_LightOriginalOffset_program_length
import Theorems.hex_5f.hex_d1.Thm_ThreeSum_LightSourceBucketBuild_program_length
import Theorems.hex_de.hex_72.Thm_ThreeSum_LightSourceBucketSetup_program_length
import Theorems.hex_6d.hex_b9.Thm_ThreeSum_LightTernaryBankAssembly_program_length
import Theorems.hex_3a.hex_2c.Thm_ThreeSum_LightTernaryBankStages_program_length
import Theorems.hex_88.hex_ec.Thm_ThreeSum_LightTernaryCountFrontend_program_length
import Theorems.hex_43.hex_86.Thm_ThreeSum_LightTernaryGroupBankStep_program_length
import Theorems.hex_fc.hex_22.Thm_ThreeSum_LightTernaryGroupedBanks_program_length
import Theorems.hex_0e.hex_00.Thm_ThreeSum_LightTernaryNearPair_program_length
import Theorems.hex_f1.hex_63.Thm_ThreeSum_LightTernaryNearSetup_program_length
import Theorems.hex_88.hex_bf.Thm_ThreeSum_LightTernaryPreparedWanted_program_length
import Theorems.hex_13.hex_dd.Thm_ThreeSum_LightTernarySourceCountHost_program_length
import Theorems.hex_f3.hex_f8.Thm_ThreeSum_LightTernaryWantedQuery_program_length
import Theorems.hex_4d.hex_05.Thm_ThreeSum_LightTernaryWantedRows_program_length
import Theorems.hex_77.hex_26.Thm_ThreeSum_LightWantedSetup_program_length
import Theorems.hex_55.hex_10.Thm_ThreeSum_LightWeightedBankAssembly_program_length
import Theorems.hex_c9.hex_95.Thm_ThreeSum_LightWeightedBankStages_program_length
import Theorems.hex_2f.hex_44.Thm_ThreeSum_LightWeightedCountFrontend_program_length
import Theorems.hex_0a.hex_25.Thm_ThreeSum_LightWeightedGlobalCertifiedMomentDriver_program_length
import Theorems.hex_f2.hex_16.Thm_ThreeSum_LightWeightedGlobalMomentReporter_program_length
import Theorems.hex_b8.hex_a6.Thm_ThreeSum_LightWeightedGroupBankStep_program_length
import Theorems.hex_45.hex_fb.Thm_ThreeSum_LightWeightedGroupedBanks_program_length
import Theorems.hex_7a.hex_a3.Thm_ThreeSum_LightWeightedNearPair_program_length
import Theorems.hex_5f.hex_64.Thm_ThreeSum_LightWeightedNearSetup_program_length
import Theorems.hex_6c.hex_91.Thm_ThreeSum_LightWeightedPreparedWanted_program_length
import Theorems.hex_02.hex_46.Thm_ThreeSum_LightWeightedSourceCountHost_program_length
import Theorems.hex_59.hex_b7.Thm_ThreeSum_LightWeightedWantedQuery_program_length
import Theorems.hex_ea.hex_a4.Thm_ThreeSum_LightWeightedWantedRows_program_length
attribute [local simp] ThreeSum.LightOriginalCollisionCleanup.program_length
attribute [local simp] ThreeSum.LightTernaryBankAssembly.program_length
attribute [local simp] ThreeSum.LightTernaryBankStages.program_length
attribute [local simp] ThreeSum.LightTernaryCountFrontend.program_length
attribute [local simp] ThreeSum.LightTernaryGroupedBanks.program_length
attribute [local simp] ThreeSum.LightTernaryNearPair.program_length
attribute [local simp] ThreeSum.LightTernaryNearSetup.program_length
attribute [local simp] ThreeSum.LightTernaryPreparedWanted.program_length
attribute [local simp] ThreeSum.LightTernarySourceCountHost.program_length
attribute [local simp] ThreeSum.LightTernaryWantedQuery.program_length
attribute [local simp] ThreeSum.LightTernaryWantedRows.program_length
attribute [local simp] ThreeSum.LightWeightedBankAssembly.program_length
attribute [local simp] ThreeSum.LightWeightedBankStages.program_length
attribute [local simp] ThreeSum.LightWeightedCountFrontend.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalCertifiedMomentDriver.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalMomentReporter.program_length
attribute [local simp] ThreeSum.LightWeightedGroupedBanks.program_length
attribute [local simp] ThreeSum.LightWeightedNearPair.program_length
attribute [local simp] ThreeSum.LightWeightedNearSetup.program_length
attribute [local simp] ThreeSum.LightWeightedPreparedWanted.program_length
attribute [local simp] ThreeSum.LightWeightedSourceCountHost.program_length
attribute [local simp] ThreeSum.LightWeightedWantedQuery.program_length
attribute [local simp] ThreeSum.LightWeightedWantedRows.program_length


set_option autoImplicit false
noncomputable section
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
open ThreeSum ThreeSum.LightWeightedGlobalPostSelection
open Light TernaryMomentSchedule

theorem ThreeSum.LightWeightedGlobalPostSelection.program_length {N : ℕ} (S : WeightedSourceCountExecutionFactory.Setup N) (H : ℕ) :
    (program S H).length = 139*(channels (2*H+1)).length+18 := by sorry

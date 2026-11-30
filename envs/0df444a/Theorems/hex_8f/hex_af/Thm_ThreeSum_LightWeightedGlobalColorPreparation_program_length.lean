-- Prove2me | Theorems.hex_8f.hex_af.Thm_ThreeSum_LightWeightedGlobalColorPreparation_program_length
-- name    : ThreeSum.LightWeightedGlobalColorPreparation.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:09:49.965648+00:00
-- url     : https://prove2.me/theorems/8faf866b-5991-4b84-bc21-65949f0288c2
-- title:
--   Light Weighted Global Color Preparation: program length
-- statement:
--   The Light Weighted Global Color Preparation construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryColorPreparation.lean#L72-L72
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryColorPreparation.lean#L72-L72

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_c5.hex_0e.Def_Submission_ThreeSum_LightTernaryColorPrelude
import Definitions.hex_10.hex_fb.Def_Submission_ThreeSum_LightTernarySignedMatrix
import Definitions.hex_24.hex_19.Def_Submission_ThreeSum_LightTernaryCarryCodes
import Definitions.hex_6a.hex_1a.Def_Submission_ThreeSum_LightTernaryRequesterMatrix
import Definitions.hex_f2.hex_74.Def_Submission_Weighted_Global_LightTernaryGlobalPrelude
import Definitions.hex_e0.hex_db.Def_Submission_Weighted_Global_LightTernaryColorPreparation
import Theorems.hex_c5.hex_9a.Thm_ThreeSum_LightBandPreprocessing_program_length
import Theorems.hex_a8.hex_24.Thm_ThreeSum_LightColorBands_program_length
import Theorems.hex_80.hex_cf.Thm_ThreeSum_LightIrreducibleFinder_program_length
import Theorems.hex_50.hex_32.Thm_ThreeSum_LightTernaryColorPrelude_program_length
import Theorems.hex_aa.hex_82.Thm_ThreeSum_LightTernaryRequesterMatrix_program_length
import Theorems.hex_55.hex_10.Thm_ThreeSum_LightWeightedBankAssembly_program_length
import Theorems.hex_c9.hex_95.Thm_ThreeSum_LightWeightedBankStages_program_length
import Theorems.hex_42.hex_c3.Thm_ThreeSum_LightWeightedGlobalGlobalPrelude_program_length
import Theorems.hex_7a.hex_a3.Thm_ThreeSum_LightWeightedNearPair_program_length
import Theorems.hex_5f.hex_64.Thm_ThreeSum_LightWeightedNearSetup_program_length
import Theorems.hex_6c.hex_91.Thm_ThreeSum_LightWeightedPreparedWanted_program_length
import Theorems.hex_59.hex_b7.Thm_ThreeSum_LightWeightedWantedQuery_program_length
attribute [local simp] ThreeSum.LightIrreducibleFinder.program_length
attribute [local simp] ThreeSum.LightTernaryColorPrelude.program_length
attribute [local simp] ThreeSum.LightTernaryRequesterMatrix.program_length
attribute [local simp] ThreeSum.LightWeightedBankAssembly.program_length
attribute [local simp] ThreeSum.LightWeightedBankStages.program_length
attribute [local simp] ThreeSum.LightWeightedGlobalGlobalPrelude.program_length
attribute [local simp] ThreeSum.LightWeightedNearPair.program_length
attribute [local simp] ThreeSum.LightWeightedNearSetup.program_length
attribute [local simp] ThreeSum.LightWeightedPreparedWanted.program_length
attribute [local simp] ThreeSum.LightWeightedWantedQuery.program_length


set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedGlobalColorPreparation
open Light
set_option maxRecDepth 20000

theorem ThreeSum.LightWeightedGlobalColorPreparation.program_length (radix : ℕ) : (program radix).length=51 := by sorry

attribute [defeq] ThreeSum.LightWeightedGlobalColorPreparation.program_length

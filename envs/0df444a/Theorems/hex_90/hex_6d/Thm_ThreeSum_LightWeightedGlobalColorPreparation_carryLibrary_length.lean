-- Prove2me | Theorems.hex_90.hex_6d.Thm_ThreeSum_LightWeightedGlobalColorPreparation_carryLibrary_length
-- name    : ThreeSum.LightWeightedGlobalColorPreparation.carryLibrary_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:57:30.003216+00:00
-- url     : https://prove2.me/theorems/906d7704-75b8-4ee6-b042-4958755998bf
-- title:
--   Light Weighted Global Color Preparation: carry Library length
-- statement:
--   The Light Weighted Global Color Preparation construction uses the carry Library length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryColorPreparation.lean#L70-L70
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryColorPreparation.lean#L70-L70

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_c5.hex_0e.Def_Submission_ThreeSum_LightTernaryColorPrelude
import Definitions.hex_10.hex_fb.Def_Submission_ThreeSum_LightTernarySignedMatrix
import Definitions.hex_24.hex_19.Def_Submission_ThreeSum_LightTernaryCarryCodes
import Definitions.hex_6a.hex_1a.Def_Submission_ThreeSum_LightTernaryRequesterMatrix
import Definitions.hex_f2.hex_74.Def_Submission_Weighted_Global_LightTernaryGlobalPrelude
import Definitions.hex_e0.hex_db.Def_Submission_Weighted_Global_LightTernaryColorPreparation
set_option autoImplicit false
open ThreeSum ThreeSum.LightWeightedGlobalColorPreparation
open Light
set_option maxRecDepth 20000

theorem ThreeSum.LightWeightedGlobalColorPreparation.carryLibrary_length : carryLibrary.length=42 := by sorry

attribute [defeq] ThreeSum.LightWeightedGlobalColorPreparation.carryLibrary_length

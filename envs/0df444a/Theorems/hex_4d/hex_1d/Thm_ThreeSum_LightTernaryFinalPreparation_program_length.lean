-- Prove2me | Theorems.hex_4d.hex_1d.Thm_ThreeSum_LightTernaryFinalPreparation_program_length
-- name    : ThreeSum.LightTernaryFinalPreparation.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:54:18.939199+00:00
-- url     : https://prove2.me/theorems/4d1d8f6c-b71a-463b-b979-4ba62eabaa80
-- title:
--   Light Ternary Final Preparation: program length
-- statement:
--   The Light Ternary Final Preparation construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryFinalPreparation.lean#L81-L81
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryFinalPreparation.lean#L81-L81

import Definitions.hex_e7.hex_d6.Def_Submission_ThreeSum_LightOriginalCollisionScore
import Definitions.hex_c9.hex_24.Def_Submission_ThreeSum_LightSubsetAddress
import Definitions.hex_09.hex_44.Def_Submission_ThreeSum_LightTernaryFinalPreparation
import Theorems.hex_61.hex_71.Thm_ThreeSum_LightOriginalCollisionScore_program_length
attribute [local simp] ThreeSum.LightOriginalCollisionScore.program_length


set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightTernaryFinalPreparation
open Light LightSubsetAddress
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {lim : Limits}

theorem ThreeSum.LightTernaryFinalPreparation.program_length : program.length = 6 := by sorry

attribute [defeq] ThreeSum.LightTernaryFinalPreparation.program_length

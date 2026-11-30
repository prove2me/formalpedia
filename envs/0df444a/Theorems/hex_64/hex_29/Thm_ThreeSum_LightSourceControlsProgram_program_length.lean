-- Prove2me | Theorems.hex_64.hex_29.Thm_ThreeSum_LightSourceControlsProgram_program_length
-- name    : ThreeSum.LightSourceControlsProgram.program_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T12:41:18.957796+00:00
-- url     : https://prove2.me/theorems/64293f81-9c52-450e-9e05-c3fc77ac6a2c
-- title:
--   Light Source Controls Program: program length
-- statement:
--   The Light Source Controls Program construction uses the program length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSourceControlsProgram.lean#L17-L17
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightSourceControlsProgram.lean#L17-L17

import Definitions.hex_fb.hex_19.Def_Submission_ThreeSum_LightSourceControls
import Definitions.hex_2c.hex_1c.Def_Submission_ThreeSum_LightSourceControlsProgram
import Theorems.hex_92.hex_1d.Thm_ThreeSum_LightBlockSourceBatchProgram_program_length
import Theorems.hex_5c.hex_15.Thm_ThreeSum_LightBlockSourceCatalogProgram_program_length
import Theorems.hex_b1.hex_1e.Thm_ThreeSum_LightBlockSourceRetainedProgram_program_length
import Theorems.hex_5e.hex_7a.Thm_ThreeSum_LightSourceBandBanksProgram_program_length
import Theorems.hex_2f.hex_b4.Thm_ThreeSum_LightSourceBandPair_program_length
import Theorems.hex_65.hex_db.Thm_ThreeSum_LightSourceBandProgram_program_length
import Theorems.hex_21.hex_99.Thm_ThreeSum_LightSourceBucketOriginal_program_length
import Theorems.hex_1a.hex_69.Thm_ThreeSum_LightSourceOccurrenceArray_program_length
import Theorems.hex_17.hex_fc.Thm_ThreeSum_LightSourceRetainedStages_program_length

set_option autoImplicit false
open ThreeSum ThreeSum.LightSourceControlsProgram
open Light

theorem ThreeSum.LightSourceControlsProgram.program_length : program.length=14 := by sorry

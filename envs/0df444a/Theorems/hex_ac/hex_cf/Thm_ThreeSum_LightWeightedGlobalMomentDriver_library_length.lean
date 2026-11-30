-- Prove2me | Theorems.hex_ac.hex_cf.Thm_ThreeSum_LightWeightedGlobalMomentDriver_library_length
-- name    : ThreeSum.LightWeightedGlobalMomentDriver.library_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T14:49:30.882204+00:00
-- url     : https://prove2.me/theorems/accf6638-74fd-45d5-9ba9-a0ddedd827ea
-- title:
--   Light Weighted Global Moment Driver: library length
-- statement:
--   The Light Weighted Global Moment Driver construction uses the library length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryMomentDriver.lean#L25-L32
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryMomentDriver.lean#L25-L32

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_44.hex_2e.Def_Submission_Weighted_Global_LightTernaryMomentSourceProgram
import Definitions.hex_2c.hex_15.Def_Submission_ThreeSum_LightTernaryFixedChannelLoop
import Definitions.hex_74.hex_fc.Def_Submission_ThreeSum_TernaryMomentMatrixInvariant
import Definitions.hex_ed.hex_dd.Def_Submission_Weighted_Global_LightTernaryMomentDriver
import Theorems.hex_26.hex_5e.Thm_ThreeSum_LightWeightedCountFrontend_library

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedGlobalMomentDriver
open Light TernaryMomentSchedule
set_option maxHeartbeats 2000000

theorem ThreeSum.LightWeightedGlobalMomentDriver.library_length (xl yl zl xr yr zr : List ℤ) (steps : List (ℕ×ℕ)) :
    (library xl yl zl xr yr zr steps).length=139*steps.length := by sorry

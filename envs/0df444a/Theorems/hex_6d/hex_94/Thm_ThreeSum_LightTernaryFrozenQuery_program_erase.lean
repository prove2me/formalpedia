-- Prove2me | Theorems.hex_6d.hex_94.Thm_ThreeSum_LightTernaryFrozenQuery_program_erase
-- name    : ThreeSum.LightTernaryFrozenQuery.program_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:32:21.481373+00:00
-- url     : https://prove2.me/theorems/6d94f953-aa35-4c63-b41a-cd7084a10cdf
-- title:
--   Light Ternary Frozen Query: program erase
-- statement:
--   The Light Ternary Frozen Query construction uses the program erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryFrozenQuery.lean#L61-L61
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryFrozenQuery.lean#L61-L61

import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Definitions.hex_6e.hex_64.Def_Submission_ThreeSum_LightTernaryCodes
import Definitions.hex_22.hex_f5.Def_Submission_ThreeSum_TernaryReconstruction
import Definitions.hex_80.hex_25.Def_Submission_ThreeSum_LightTernaryFrozenQuery
set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryFrozenQuery
open Light

theorem ThreeSum.LightTernaryFrozenQuery.program_erase : program[5]? = some (LightMaskErase.body 5) := by sorry

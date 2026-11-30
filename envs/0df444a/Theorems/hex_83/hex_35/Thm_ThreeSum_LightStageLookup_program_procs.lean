-- Prove2me | Theorems.hex_83.hex_35.Thm_ThreeSum_LightStageLookup_program_procs
-- name    : ThreeSum.LightStageLookup.program_procs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:56:01.061608+00:00
-- url     : https://prove2.me/theorems/833564f5-8610-4458-85c5-6b1e96eb0d26
-- title:
--   Light Stage Lookup: program procs
-- statement:
--   The Light Stage Lookup construction uses the program procs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightStageLookup.lean#L80-L81
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightStageLookup.lean#L80-L81

import Definitions.hex_fa.hex_65.Def_Submission_ThreeSum_LightZetaStages
import Definitions.hex_2f.hex_f8.Def_Submission_ThreeSum_LightBoxStages
import Definitions.hex_0d.hex_06.Def_Submission_ThreeSum_LightDownsetAddress
import Definitions.hex_4d.hex_b4.Def_Submission_ThreeSum_LightStageLookup
import Theorems.hex_ae.hex_76.Thm_ThreeSum_LightBoxStages_program_procs
import Theorems.hex_bb.hex_9f.Thm_ThreeSum_LightDownsetAddress_program_procs
import Theorems.hex_5d.hex_8b.Thm_ThreeSum_LightDownsetSize_program_procs
import Theorems.hex_ce.hex_6c.Thm_ThreeSum_LightSubsetSetup_program_procs
import Theorems.hex_6c.hex_ca.Thm_ThreeSum_LightZetaCell_program_procs
import Theorems.hex_20.hex_73.Thm_ThreeSum_LightZetaPass_program_procs
import Theorems.hex_41.hex_98.Thm_ThreeSum_LightZetaStages_program_procs

set_option autoImplicit false
open ThreeSum ThreeSum.LightStageLookup
open Light ThreeSum.SubsetAddress ThreeSum.LightPascal ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightStageLookup.program_procs : LightSubsetSetup.Procs program 3 4 5 6 7 8 9 := by sorry

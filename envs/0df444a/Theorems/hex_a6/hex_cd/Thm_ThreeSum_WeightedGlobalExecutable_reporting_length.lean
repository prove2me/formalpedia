-- Prove2me | Theorems.hex_a6.hex_cd.Thm_ThreeSum_WeightedGlobalExecutable_reporting_length
-- name    : ThreeSum.WeightedGlobalExecutable.reporting_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T18:02:32.025778+00:00
-- url     : https://prove2.me/theorems/a6cd0b20-243f-4aa7-84b4-84ed8d6f6656
-- title:
--   Weighted Global Executable: reporting length
-- statement:
--   The Weighted Global Executable construction uses the reporting length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryExecutable.lean#L55-L57
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryExecutable.lean#L55-L57

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_de.hex_38.Def_Submission_Weighted_Global_LightTernaryFastProgram
import Definitions.hex_e1.hex_2b.Def_Submission_Weighted_Global_LightTernaryPreparedPostSelection
import Definitions.hex_27.hex_6f.Def_Submission_ThreeSum_TernaryCanonicalDictionaries
import Definitions.hex_62.hex_0d.Def_Submission_Weighted_Global_TernaryArenaSourceSetup
import Definitions.hex_2c.hex_57.Def_Submission_Weighted_Global_TernaryGoodOutputCatalog
import Definitions.hex_a8.hex_9c.Def_Submission_Weighted_Global_TernaryExecutable
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalExecutable
open Light WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps TernaryCanonicalDictionaries
variable {p m F : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalExecutable.reporting_length (maps : Fin F→Weight m p) (cap K : ℕ) :
    (reporting maps cap K).length=reportingMain (p := p) K+1 := by sorry

-- Prove2me | Theorems.hex_d4.hex_a5.Thm_ThreeSum_WeightedGlobalExecutable_color_length
-- name    : ThreeSum.WeightedGlobalExecutable.color_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T17:57:09.239719+00:00
-- url     : https://prove2.me/theorems/d4a52c47-ba58-4a51-864d-dad0c2b0daa4
-- title:
--   Weighted Global Executable: color length
-- statement:
--   The Weighted Global Executable construction uses the color length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryExecutable.lean#L59-L64
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryExecutable.lean#L59-L64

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

theorem ThreeSum.WeightedGlobalExecutable.color_length (maps : Fin F→Weight m p) (τ cap M radix K D E : ℕ)
    (Q : WeightedGlobalGoodOutputCatalog.Output m) :
    (color maps τ cap M radix K D E Q).length=colorMain (p := p) K+1 := by sorry

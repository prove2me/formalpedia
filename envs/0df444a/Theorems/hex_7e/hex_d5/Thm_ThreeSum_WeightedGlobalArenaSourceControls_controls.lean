-- Prove2me | Theorems.hex_7e.hex_d5.Thm_ThreeSum_WeightedGlobalArenaSourceControls_controls
-- name    : ThreeSum.WeightedGlobalArenaSourceControls.controls
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T16:06:32.645641+00:00
-- url     : https://prove2.me/theorems/7ed5e4e7-9d03-43f8-b843-8d4264747df7
-- title:
--   Weighted Global Arena Source Controls: controls
-- statement:
--   The Weighted Global Arena Source Controls construction uses the controls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSourceControls.lean#L73-L102
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSourceControls.lean#L73-L102

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_62.hex_0d.Def_Submission_Weighted_Global_TernaryArenaSourceSetup
import Definitions.hex_02.hex_8c.Def_Submission_Weighted_Global_TernaryArenaPairMass
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_9a.hex_13.Def_Submission_Weighted_Global_TernaryArenaSourceControls
import Theorems.hex_4e.hex_7d.Thm_ThreeSum_WeightedFrontendResources_controls
import Theorems.hex_29.hex_f6.Thm_ThreeSum_WeightedGlobalFrontendResources_controls

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaSourceControls
open Light WeightedGlobalArenaSourceSetup WeightedGlobalLocalParameters WeightedGlobalNativeCompleteFrontend
open WeightedGlobalCoverGoodMaps LightTernarySourceHost
variable {p m F r : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalArenaSourceControls.controls {lim : Limits} {d fr : ℕ} (maps : Fin F→Weight m p) (cap : ℕ)
    (I : Input) (right : Bool) (h : (need (r := r) maps cap I right).Ok lim fr d) :
    Controls (r := r) maps cap I right lim d := by sorry

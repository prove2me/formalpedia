-- Prove2me | Theorems.hex_89.hex_b2.Thm_ThreeSum_WeightedGlobalArenaPairMass_envelope_powerBound
-- name    : ThreeSum.WeightedGlobalArenaPairMass.envelope_powerBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T15:58:35.647356+00:00
-- url     : https://prove2.me/theorems/89b27d85-73f9-4b5b-817e-a03bbea20755
-- title:
--   Weighted Global Arena Pair Mass: envelope power Bound
-- statement:
--   The Weighted Global Arena Pair Mass construction uses the envelope power Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPairMass.lean#L74-L81
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaPairMass.lean#L74-L81

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_62.hex_0d.Def_Submission_Weighted_Global_TernaryArenaSourceSetup
import Definitions.hex_37.hex_ec.Def_Submission_Weighted_Global_TernaryNativeMomentBounds
import Definitions.hex_d5.hex_a5.Def_Submission_Weighted_Global_TernarySignedPadding
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_02.hex_8c.Def_Submission_Weighted_Global_TernaryArenaPairMass
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalArenaPairMass
open WeightedGlobalArenaSourceSetup TernaryCanonicalDictionaries WeightedGlobalNativeMomentBounds
open WeightedGlobalNativeCompleteFrontend
open WeightedGlobalCoverGoodMaps WeightedGlobalLocalParameters StageBounds
variable {p m F r : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalArenaPairMass.envelope_powerBound (maps : Fin F→Weight m p) (cap M : ℕ) :
    PowerBound (envelope maps cap M) (2*base maps cap+2) := by sorry

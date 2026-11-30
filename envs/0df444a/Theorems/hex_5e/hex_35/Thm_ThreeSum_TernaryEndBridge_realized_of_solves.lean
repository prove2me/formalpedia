-- Prove2me | Theorems.hex_5e.hex_35.Thm_ThreeSum_TernaryEndBridge_realized_of_solves
-- name    : ThreeSum.TernaryEndBridge.realized_of_solves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:41:14.095226+00:00
-- url     : https://prove2.me/theorems/5e3539da-7d27-4647-9c74-65875643bd94
-- title:
--   Ternary End Bridge: realized of solves
-- statement:
--   The Ternary End Bridge construction uses the realized of solves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryEndBridge.lean#L21-L25
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryEndBridge.lean#L21-L25

import Definitions.hex_4d.hex_d0.Def_Submission_ThreeSumApsp_RunningTimes_Sec3_Theorem22_ThreeSumLayout
import Definitions.hex_22.hex_a0.Def_Submission_ThreeSumApsp_RunningTimes_FromClaims_Bounds
import Definitions.hex_6e.hex_c4.Def_Submission_ThreeSumApsp_Statements_Exponents
import Definitions.hex_5d.hex_51.Def_Submission_ThreeSum_TernaryEndBridge
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryEndBridge
open Light
noncomputable section

theorem ThreeSum.TernaryEndBridge.realized_of_solves {P : Program} {p : ℕ}
    {T : ℕ → ℕ → ℕ} {need : ℕ → ℕ → Need}
    (hs : Solves s3Task P p T need) (hp : PolyNeed need) :
    ThreeSumApsp.WordRam.Realized EndStatement.ThreeSum (timeUpTo T) := by sorry

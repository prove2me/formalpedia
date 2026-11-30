-- Prove2me | Theorems.hex_b0.hex_55.Thm_ThreeSum_TernaryCarryCode_carryFromCode_valid
-- name    : ThreeSum.TernaryCarryCode.carryFromCode_valid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:07:02.176471+00:00
-- url     : https://prove2.me/theorems/b055d6af-295a-4bf5-97dd-e961d0fab334
-- title:
--   Ternary Carry Code: carry From Code valid
-- statement:
--   The Ternary Carry Code construction uses the carry From Code valid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCarryCode.lean#L81-L86
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCarryCode.lean#L81-L86

import Definitions.hex_ae.hex_ec.Def_Submission_ThreeSum_TernarySignedReduction
import Definitions.hex_94.hex_27.Def_Submission_ThreeSum_TernarySignedModes
import Mathlib.Data.Nat.Digits.Lemmas
import Definitions.hex_a0.hex_04.Def_Submission_ThreeSumApsp_Util_List
import Definitions.hex_cd.hex_a3.Def_Submission_ThreeSum_TernaryCarryCode
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryCarryCode
open TernarySignedDigits TernarySignedReduction Finset

theorem ThreeSum.TernaryCarryCode.carryFromCode_valid {J q : ℕ} (hq : digit 2 q 0=0) :
    ValidCarry (carryFromCode J q) := by sorry

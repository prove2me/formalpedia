-- Prove2me | Theorems.hex_b3.hex_98.Thm_ThreeSum_TernaryWeightChannels_scalarPower_eval
-- name    : ThreeSum.TernaryWeightChannels.scalarPower_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:40:30.528443+00:00
-- url     : https://prove2.me/theorems/b398c527-449b-48c8-a0f1-c5ffc2a28c8e
-- title:
--   Ternary Weight Channels: scalar Power eval
-- statement:
--   The Ternary Weight Channels construction uses the scalar Power eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryWeightChannels.lean#L24-L25
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryWeightChannels.lean#L24-L25

import Definitions.hex_c0.hex_29.Def_Submission_ThreeSum_TernaryWeightedPhysicalSources
import Definitions.hex_ba.hex_2d.Def_Submission_ThreeSum_LightFixedArithmetic
import Definitions.hex_55.hex_b7.Def_Submission_ThreeSum_TernaryWeightChannels
set_option autoImplicit false
open ThreeSum ThreeSum.TernaryWeightChannels
open Finset LightFixedArithmetic TernaryJointType TernaryWeightedPhysicalSources
open scoped BigOperators

theorem ThreeSum.TernaryWeightChannels.scalarPower_eval (k : ℕ) (x : ℕ→ℤ) :
    (scalarPower k).eval x=(x 0)^k := by sorry

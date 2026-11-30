-- Prove2me | Theorems.hex_c5.hex_14.Thm_ThreeSum_TernaryCoverScale_carry_factor_le
-- name    : ThreeSum.TernaryCoverScale.carry_factor_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:51:19.545243+00:00
-- url     : https://prove2.me/theorems/c5148231-59eb-4f24-9599-a7a7574aa2fc
-- title:
--   Ternary Cover Scale: carry factor le
-- statement:
--   The Ternary Cover Scale construction uses the carry factor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCoverScale.lean#L311-L316
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryCoverScale.lean#L311-L316

import Definitions.hex_ef.hex_ff.Def_Submission_ThreeSum_TernaryCoverCapParameters
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d6.hex_3b.Def_Submission_ThreeSum_TernaryCoverScale
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryCoverScale
open TernaryJointType TernaryCoverLocal TernaryLocalParameters
open TernaryTypeLowerBound TernaryCoverCapParameters TernaryCoverFrequency

theorem ThreeSum.TernaryCoverScale.carry_factor_le (C c d b : ℕ)
    (hb : b ≤ c*(fixedLength (scale C c d)+1)^d) :
    b*(family (scale C c d) (momentOrder C)).length*
      rawThreshold (prime (scale C c d)) (sourceCap (scale C c d) (prime (scale C c d)))
        (momentOrder C) ≤ localFactor C c d := by sorry

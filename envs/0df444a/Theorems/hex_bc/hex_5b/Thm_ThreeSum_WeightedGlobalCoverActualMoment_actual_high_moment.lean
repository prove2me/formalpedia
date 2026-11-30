-- Prove2me | Theorems.hex_bc.hex_5b.Thm_ThreeSum_WeightedGlobalCoverActualMoment_actual_high_moment
-- name    : ThreeSum.WeightedGlobalCoverActualMoment.actual_high_moment
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:18:11.650201+00:00
-- url     : https://prove2.me/theorems/bc5b8a8e-3956-4a00-9971-ba6b51a99400
-- title:
--   Weighted Global Cover Actual Moment: actual high moment
-- statement:
--   The Weighted Global Cover Actual Moment construction uses the actual high moment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryCoverActualMoment.lean#L66-L96
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryCoverActualMoment.lean#L66-L96

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_bf.hex_51.Def_Submission_ThreeSum_TernaryCoverHighMoment
import Definitions.hex_f6.hex_c9.Def_Submission_Weighted_GlobalLocalParameters
import Definitions.hex_6e.hex_1e.Def_Submission_Weighted_Global_TernaryCoverActualMoment
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCoverActualMoment
open Finset TernaryJointType TernaryCoverLocal TernaryCoverHashes
open TernaryCoverHighMoment TernaryCoverRankFibers WeightedGlobalLocalParameters
open TernaryCoverOutputCap
open scoped BigOperators

theorem ThreeSum.WeightedGlobalCoverActualMoment.actual_high_moment (m p : ℕ) [Fact p.Prime] (hp : 4 < p)
    (hP : (vertices (fixedLength m) (fixedPi m)).card *
      (2 ^ (fixedPi m 1) * 3 ^ (fixedPi m 2)) ≤ p ^ 2)
    (k : ℕ) (a b : ZMod p) :
    (∑ w : Coordinate (Fin (fixedLength m)) → ZMod p,
      TernaryCoverFibers.rawPairCount
        (leftHash (α := fixedAlpha m) (π := fixedPi m) w) (rightHash w) a b ^ k) ≤
      3 ^ (4*k^2) * Fintype.card (Coordinate (Fin (fixedLength m)) → ZMod p) := by sorry

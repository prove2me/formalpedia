-- Prove2me | Theorems.hex_c0.hex_15.Thm_Sqrt6KissingBound_unitBallVolumeReal_antitone_from_six
-- name    : Sqrt6KissingBound.unitBallVolumeReal_antitone_from_six
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T06:12:05.368179+00:00
-- url     : https://prove2.me/theorems/c015baae-5070-4a90-9906-d26d58f09d08
-- title:
--   Sqrt6 Kissing Bound: unit Ball Volume Real antitone from six
-- statement:
--   The Sqrt6 Kissing Bound construction uses the unit Ball Volume Real antitone from six property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/sebastienpalcoux/sqrt6-kissing-bound/blob/cc87870ad897f0fe15e3cdffd3d7acd15f0c1ba9/Sqrt6KissingBound/BallVolumes.lean#L110-L121
-- source:
--   https://github.com/sebastienpalcoux/sqrt6-kissing-bound/blob/cc87870ad897f0fe15e3cdffd3d7acd15f0c1ba9/Sqrt6KissingBound/BallVolumes.lean#L110-L121

import Definitions.hex_78.hex_bc.Def_Sqrt6KissingBound_ProfileIntegralReal
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_35.hex_b7.Def_Sqrt6KissingBound_BallVolumes
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal Real

theorem Sqrt6KissingBound.unitBallVolumeReal_antitone_from_six (n : ℕ) (hn : 6 ≤ n) :
    unitBallVolumeReal n ≤ unitBallVolumeReal (n - 1) := by sorry

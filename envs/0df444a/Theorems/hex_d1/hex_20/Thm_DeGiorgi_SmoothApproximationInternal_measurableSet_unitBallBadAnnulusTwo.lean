-- Prove2me | Theorems.hex_d1.hex_20.Thm_DeGiorgi_SmoothApproximationInternal_measurableSet_unitBallBadAnnulusTwo
-- name    : DeGiorgi.SmoothApproximationInternal.measurableSet_unitBallBadAnnulusTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:13:14.439586+00:00
-- url     : https://prove2.me/theorems/d120e875-e609-5bec-a5a2-7f7c0e55a7e3
-- title:
--   Smooth Approximation Internal: measurable Set unit Ball Bad Annulus Two
-- statement:
--   The Smooth Approximation Internal construction uses the measurable Set unit Ball Bad Annulus Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L46-L50
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L46-L50

import Definitions.hex_10.hex_73.Def_DeGiorgi_BallExtension_SmoothCore
import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open DeGiorgi.SmoothApproximationInternal
omit [NeZero d]

theorem DeGiorgi.SmoothApproximationInternal.measurableSet_unitBallBadAnnulusTwo (ε : ℝ) :
    MeasurableSet (unitBallBadAnnulusTwo (d := d) ε) := by sorry

-- Prove2me | Theorems.hex_62.hex_ac.Thm_DeGiorgi_SmoothApproximationInternal_closedBall_sphereTwoRadial_subset_control
-- name    : DeGiorgi.SmoothApproximationInternal.closedBall_sphereTwoRadial_subset_control
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:32.927668+00:00
-- url     : https://prove2.me/theorems/62ac5f41-9977-5485-98b0-d4ba8febac87
-- title:
--   Smooth Approximation Internal: closed Ball sphere Two Radial subset control
-- statement:
--   The Smooth Approximation Internal construction uses the closed Ball sphere Two Radial subset control property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L951-L971
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L951-L971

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

theorem DeGiorgi.SmoothApproximationInternal.closedBall_sphereTwoRadial_subset_control {ε : ℝ} {x : E}
    (hε : ε ≤ (1 / 5 : ℝ)) (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    Metric.closedBall (sphereTwoRadial x) ε ⊆ sphereTwoControl (d := d) := by sorry

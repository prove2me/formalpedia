-- Prove2me | Theorems.hex_80.hex_9e.Thm_DeGiorgi_SmoothApproximationInternal_closedBall_sphereOneRadial_subset_control
-- name    : DeGiorgi.SmoothApproximationInternal.closedBall_sphereOneRadial_subset_control
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:28.970324+00:00
-- url     : https://prove2.me/theorems/809e9915-3b24-5478-8392-b297243f0fbe
-- title:
--   Smooth Approximation Internal: closed Ball sphere One Radial subset control
-- statement:
--   The Smooth Approximation Internal construction uses the closed Ball sphere One Radial subset control property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L928-L948
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L928-L948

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

theorem DeGiorgi.SmoothApproximationInternal.closedBall_sphereOneRadial_subset_control {ε : ℝ} {x : E}
    (hε : ε ≤ (1 / 5 : ℝ)) (hx : x ∈ unitBallBadAnnulusOne (d := d) ε) :
    Metric.closedBall (sphereOneRadial x) ε ⊆ sphereOneControl (d := d) := by sorry

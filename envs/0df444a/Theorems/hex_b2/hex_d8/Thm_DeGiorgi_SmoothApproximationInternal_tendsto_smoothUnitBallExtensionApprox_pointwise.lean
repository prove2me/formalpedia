-- Prove2me | Theorems.hex_b2.hex_d8.Thm_DeGiorgi_SmoothApproximationInternal_tendsto_smoothUnitBallExtensionApprox_pointwise
-- name    : DeGiorgi.SmoothApproximationInternal.tendsto_smoothUnitBallExtensionApprox_pointwise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:13:31.100325+00:00
-- url     : https://prove2.me/theorems/b2d829f1-72dc-599c-8c4d-347c54e3ef8c
-- title:
--   Smooth Approximation Internal: tendsto smooth Unit Ball Extension Approx pointwise
-- statement:
--   The Smooth Approximation Internal construction uses the tendsto smooth Unit Ball Extension Approx pointwise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L242-L292
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L242-L292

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

theorem DeGiorgi.SmoothApproximationInternal.tendsto_smoothUnitBallExtensionApprox_pointwise
    {ψ : E → ℝ} {x : E}
    (hx1 : ‖x‖ ≠ 1) (hx2 : ‖x‖ ≠ 2) :
    Tendsto
      (fun n => smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x)
      atTop (nhds (unitBallExtension (d := d) ψ x)) := by sorry

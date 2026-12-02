-- Prove2me | Theorems.hex_8e.hex_7b.Thm_DeGiorgi_SmoothApproximationInternal_mem_sphereTwoRadial_of_mem_badAnnulusTwo
-- name    : DeGiorgi.SmoothApproximationInternal.mem_sphereTwoRadial_of_mem_badAnnulusTwo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:37.955824+00:00
-- url     : https://prove2.me/theorems/8e7be1af-d3b9-588d-96f1-e6b00472cf92
-- title:
--   Smooth Approximation Internal: mem sphere Two Radial of mem bad Annulus Two
-- statement:
--   The Smooth Approximation Internal construction uses the mem sphere Two Radial of mem bad Annulus Two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L872-L881
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L872-L881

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

theorem DeGiorgi.SmoothApproximationInternal.mem_sphereTwoRadial_of_mem_badAnnulusTwo {ε : ℝ} (hε : ε < 2) {x : E}
    (hx : x ∈ unitBallBadAnnulusTwo (d := d) ε) :
    sphereTwoRadial x ∈ Metric.sphere (0 : E) 2 := by sorry

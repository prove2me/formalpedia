-- Prove2me | Theorems.hex_a1.hex_72.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
-- name    : DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:47.740778+00:00
-- url     : https://prove2.me/theorems/a17259ad-eb99-5c49-87f4-1d28996718a8
-- title:
--   Smooth Approximation Internal: smooth Unit Ball Extension Approx eq unit Ball Extension of not mem bad Set
-- statement:
--   The Smooth Approximation Internal construction uses the smooth Unit Ball Extension Approx eq unit Ball Extension of not mem bad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L724-L751
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L724-L751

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

theorem DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionApprox_eq_unitBallExtension_of_not_mem_badSet
    {ψ : E → ℝ} {n : ℕ} {x : E}
    (hx : x ∉ unitBallBadSet (d := d) (unitBallApproxEps n)) :
    smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x =
      unitBallExtension (d := d) ψ x := by sorry

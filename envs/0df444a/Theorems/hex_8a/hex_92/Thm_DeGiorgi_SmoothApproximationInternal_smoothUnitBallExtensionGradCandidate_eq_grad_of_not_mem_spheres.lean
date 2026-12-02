-- Prove2me | Theorems.hex_8a.hex_92.Thm_DeGiorgi_SmoothApproximationInternal_smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres
-- name    : DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:16:42.943843+00:00
-- url     : https://prove2.me/theorems/8a92c2d3-9c8b-5b49-87ac-fb045e735183
-- title:
--   Smooth Approximation Internal: smooth Unit Ball Extension Grad Candidate eq grad of not mem spheres
-- statement:
--   The Smooth Approximation Internal construction uses the smooth Unit Ball Extension Grad Candidate eq grad of not mem spheres property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L417-L453
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L417-L453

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

theorem DeGiorgi.SmoothApproximationInternal.smoothUnitBallExtensionGradCandidate_eq_grad_of_not_mem_spheres
    {ψ : E → ℝ} {x : E}
    (hx1 : x ∉ Metric.sphere (0 : E) 1)
    (hx2 : x ∉ Metric.sphere (0 : E) 2) :
    smoothUnitBallExtensionGradCandidate (d := d) ψ x =
      smoothUnitBallExtensionGrad (d := d) ψ x := by sorry

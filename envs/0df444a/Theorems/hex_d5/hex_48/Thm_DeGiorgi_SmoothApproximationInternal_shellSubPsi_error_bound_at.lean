-- Prove2me | Theorems.hex_d5.hex_48.Thm_DeGiorgi_SmoothApproximationInternal_shellSubPsi_error_bound_at
-- name    : DeGiorgi.SmoothApproximationInternal.shellSubPsi_error_bound_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:40.622928+00:00
-- url     : https://prove2.me/theorems/d5486e32-6352-5aa9-b153-b72e5a596ecc
-- title:
--   Smooth Approximation Internal: shell Sub Psi error bound at
-- statement:
--   The Smooth Approximation Internal construction uses the shell Sub Psi error bound at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L996-L1027
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L996-L1027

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
set_option maxHeartbeats 1600000

theorem DeGiorgi.SmoothApproximationInternal.shellSubPsi_error_bound_at
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {C : ℝ} (hC_nonneg : 0 ≤ C) (hC : ∀ x ∈ sphereOneControl (d := d),
      ‖fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y - ψ y) x‖ ≤ C)
    {n : ℕ} {x : E} (hx : x ∈ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n)) :
    ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * unitBallApproxEps n := by sorry

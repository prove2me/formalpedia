-- Prove2me | Theorems.hex_97.hex_8b.Thm_DeGiorgi_SmoothApproximationInternal_exists_shellSubPsi_fderiv_bound
-- name    : DeGiorgi.SmoothApproximationInternal.exists_shellSubPsi_fderiv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:51.9823+00:00
-- url     : https://prove2.me/theorems/978bcd32-afd3-5367-8115-529a2ffe9928
-- title:
--   Smooth Approximation Internal: exists shell Sub Psi fderiv bound
-- statement:
--   The Smooth Approximation Internal construction uses the exists shell Sub Psi fderiv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L819-L836
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L819-L836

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

theorem DeGiorgi.SmoothApproximationInternal.exists_shellSubPsi_fderiv_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ sphereOneControl (d := d),
        ‖fderiv ℝ (fun y => unitBallShellFormula (d := d) ψ y - ψ y) x‖ ≤ C := by sorry

-- Prove2me | Theorems.hex_63.hex_f4.Thm_DeGiorgi_SmoothApproximationInternal_exists_shellFormula_fderiv_bound
-- name    : DeGiorgi.SmoothApproximationInternal.exists_shellFormula_fderiv_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:54.330987+00:00
-- url     : https://prove2.me/theorems/63f4fed9-95fd-50e4-91c6-ca548c74d7cf
-- title:
--   Smooth Approximation Internal: exists shell Formula fderiv bound
-- statement:
--   The Smooth Approximation Internal construction uses the exists shell Formula fderiv bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L839-L854
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L839-L854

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

theorem DeGiorgi.SmoothApproximationInternal.exists_shellFormula_fderiv_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ sphereTwoControl (d := d),
        ‖fderiv ℝ (unitBallShellFormula (d := d) ψ) x‖ ≤ C := by sorry

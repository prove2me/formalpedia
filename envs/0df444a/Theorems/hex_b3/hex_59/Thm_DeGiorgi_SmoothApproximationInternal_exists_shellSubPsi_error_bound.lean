-- Prove2me | Theorems.hex_b3.hex_59.Thm_DeGiorgi_SmoothApproximationInternal_exists_shellSubPsi_error_bound
-- name    : DeGiorgi.SmoothApproximationInternal.exists_shellSubPsi_error_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:12:55.641806+00:00
-- url     : https://prove2.me/theorems/b359d673-2624-5567-9ce7-49dbfa8e90a0
-- title:
--   Smooth Approximation Internal: exists shell Sub Psi error bound
-- statement:
--   The Smooth Approximation Internal construction uses the exists shell Sub Psi error bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L1030-L1036
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L1030-L1036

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

theorem DeGiorgi.SmoothApproximationInternal.exists_shellSubPsi_error_bound
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x, x ∈ unitBallBadAnnulusOne (d := d) (unitBallApproxEps n) →
        ‖unitBallShellFormula (d := d) ψ x - ψ x‖ ≤ C * unitBallApproxEps n := by sorry

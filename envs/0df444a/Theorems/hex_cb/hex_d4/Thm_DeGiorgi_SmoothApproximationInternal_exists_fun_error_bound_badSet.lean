-- Prove2me | Theorems.hex_cb.hex_d4.Thm_DeGiorgi_SmoothApproximationInternal_exists_fun_error_bound_badSet
-- name    : DeGiorgi.SmoothApproximationInternal.exists_fun_error_bound_badSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:14:53.296471+00:00
-- url     : https://prove2.me/theorems/cbd4b409-94bf-561a-9130-7a9d654c2d46
-- title:
--   Smooth Approximation Internal: exists fun error bound bad Set
-- statement:
--   The Smooth Approximation Internal construction uses the exists fun error bound bad Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L1082-L1206
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/ApproximationControl.lean#L1082-L1206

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
set_option maxHeartbeats 800000

theorem DeGiorgi.SmoothApproximationInternal.exists_fun_error_bound_badSet
    {ψ : E → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n x,
        ‖smoothUnitBallExtensionApprox (d := d) (unitBallApproxEps n) ψ x -
            exactUnitBallExtensionModel (d := d) ψ x‖
          ≤ (unitBallBadSet (d := d) (unitBallApproxEps n)).indicator (fun _ => C) x := by sorry

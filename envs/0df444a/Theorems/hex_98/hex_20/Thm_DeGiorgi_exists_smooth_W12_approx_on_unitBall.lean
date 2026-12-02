-- Prove2me | Theorems.hex_98.hex_20.Thm_DeGiorgi_exists_smooth_W12_approx_on_unitBall
-- name    : DeGiorgi.exists_smooth_W12_approx_on_unitBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:51:15.467813+00:00
-- url     : https://prove2.me/theorems/9820caa4-f7fc-5840-b5ca-a4095b93ae83
-- title:
--   De Giorgi: exists smooth W12 approx on unit Ball
-- statement:
--   `L²` specialization of the unit-ball smooth approximation theorem.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Approximation.lean#L1376-L1405
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/UnitBallApproximationCore/Approximation.lean#L1376-L1405

import Definitions.hex_76.hex_e6.Def_DeGiorgi_UnitBallApproximationCore_Dilation
import Definitions.hex_74.hex_33.Def_DeGiorgi_UnitBallApproximationCore_Approximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.exists_smooth_W12_approx_on_unitBall
    {u : E → ℝ}
    (hw : MemW1pWitness 2 u (Metric.ball (0 : E) 1)) :
    ∃ ψ : ℕ → E → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n)) ∧
      (∀ n, HasCompactSupport (ψ n)) ∧
      Tendsto
        (fun n => eLpNorm (fun x => ψ n x - u x)
          2 (volume.restrict (Metric.ball (0 : E) 1)))
        atTop (nhds 0) ∧
      (∀ i : Fin d,
        Tendsto
          (fun n => eLpNorm
            (fun x => (fderiv ℝ (ψ n) x) (EuclideanSpace.single i 1) - hw.weakGrad x i)
            2 (volume.restrict (Metric.ball (0 : E) 1)))
          atTop (nhds 0)) := by sorry

-- Prove2me | Theorems.hex_77.hex_dc.Thm_DeGiorgi_regularizedLog_smallBallAverage_step_le
-- name    : DeGiorgi.regularizedLog_smallBallAverage_step_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:42.026014+00:00
-- url     : https://prove2.me/theorems/77dc0641-0f8f-5db0-940b-e3a681782f93
-- title:
--   De Giorgi: regularized Log small Ball Average step le
-- statement:
--   The De Giorgi construction uses the regularized Log small Ball Average step le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L849-L967
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L849-L967

import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
import Definitions.hex_98.hex_82.Def_DeGiorgi_Crossover_ExponentialIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.regularizedLog_smallBallAverage_step_le
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε)
    {x y : E}
    (hx : x ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hy : y ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hxy : dist x y ≤ (1 / 48 : ℝ)) :
    let v := regularizedLogFun (u := u) hε
    |⨍ z in Metric.ball x (1 / 48 : ℝ), v z ∂volume -
        ⨍ z in Metric.ball y (1 / 48 : ℝ), v z ∂volume|
      ≤ (2 : ℝ) ^ (d + 1) *
          (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) := by sorry

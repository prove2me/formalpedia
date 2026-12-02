-- Prove2me | Theorems.hex_d1.hex_7a.Thm_DeGiorgi_dist_add_lt_of_closedBall_subset_ball
-- name    : DeGiorgi.dist_add_lt_of_closedBall_subset_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:17.787202+00:00
-- url     : https://prove2.me/theorems/d17ab451-7066-5332-99f3-8229fe8c8540
-- title:
--   De Giorgi: dist add lt of closed Ball subset ball
-- statement:
--   The De Giorgi construction uses the dist add lt of closed Ball subset ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L121-L176
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L121-L176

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

theorem DeGiorgi.dist_add_lt_of_closedBall_subset_ball
    {x z : E} {R s : ℝ}
    (hs : 0 < s)
    (hsub : Metric.closedBall z s ⊆ Metric.ball x R) :
    dist z x + s < R := by sorry

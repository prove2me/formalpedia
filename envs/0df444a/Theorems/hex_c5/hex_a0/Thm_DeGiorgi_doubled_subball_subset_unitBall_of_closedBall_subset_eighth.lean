-- Prove2me | Theorems.hex_c5.hex_a0.Thm_DeGiorgi_doubled_subball_subset_unitBall_of_closedBall_subset_eighth
-- name    : DeGiorgi.doubled_subball_subset_unitBall_of_closedBall_subset_eighth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:27.360918+00:00
-- url     : https://prove2.me/theorems/c5a023c4-9f13-4816-8352-93fbc4b0c1fc
-- title:
--   De Giorgi: doubled subball subset unit Ball of closed Ball subset eighth
-- statement:
--   The De Giorgi construction uses the doubled subball subset unit Ball of closed Ball subset eighth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L827-L847
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L827-L847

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

theorem DeGiorgi.doubled_subball_subset_unitBall_of_closedBall_subset_eighth
    {x₀ z : E} {s : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hs : 0 < s)
    (hsub : Metric.closedBall z s ⊆ Metric.ball x₀ (1 / 8 : ℝ)) :
    Metric.closedBall z (2 * s) ⊆ Metric.ball (0 : E) 1 := by sorry

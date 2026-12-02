-- Prove2me | Theorems.hex_95.hex_35.Thm_DeGiorgi_ball_subset_unitBall_of_mem_halfBall_of_le_eighth
-- name    : DeGiorgi.ball_subset_unitBall_of_mem_halfBall_of_le_eighth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:09.592167+00:00
-- url     : https://prove2.me/theorems/95359b2a-4062-5161-971d-40c308303987
-- title:
--   De Giorgi: ball subset unit Ball of mem half Ball of le eighth
-- statement:
--   The De Giorgi construction uses the ball subset unit Ball of mem half Ball of le eighth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L819-L825
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L819-L825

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
omit [NeZero d]

theorem DeGiorgi.ball_subset_unitBall_of_mem_halfBall_of_le_eighth
    {x₀ : E} {R : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hR : R ≤ (1 / 8 : ℝ)) :
    Metric.ball x₀ R ⊆ Metric.ball (0 : E) 1 := by sorry

-- Prove2me | Theorems.hex_d0.hex_48.Thm_DeGiorgi_closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth
-- name    : DeGiorgi.closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:12.159709+00:00
-- url     : https://prove2.me/theorems/d04889bb-2868-58d8-a3e9-02e00a80b050
-- title:
--   De Giorgi: closed Ball subset unit Ball of mem half Ball of le eighth
-- statement:
--   The De Giorgi construction uses the closed Ball subset unit Ball of mem half Ball of le eighth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L803-L816
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L803-L816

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

theorem DeGiorgi.closedBall_subset_unitBall_of_mem_halfBall_of_le_eighth
    {x₀ : E} {R : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hR : R ≤ (1 / 8 : ℝ)) :
    Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1 := by sorry

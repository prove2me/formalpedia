-- Prove2me | Theorems.hex_4f.hex_c4.Thm_DeGiorgi_closedBall_twoMul_subset_unitBall_of_mem_halfBall
-- name    : DeGiorgi.closedBall_twoMul_subset_unitBall_of_mem_halfBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:45.071183+00:00
-- url     : https://prove2.me/theorems/4fc4a971-5ae4-50e2-8648-1936f6a3c555
-- title:
--   De Giorgi: closed Ball two Mul subset unit Ball of mem half Ball
-- statement:
--   The De Giorgi construction uses the closed Ball two Mul subset unit Ball of mem half Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L178-L201
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L178-L201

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

theorem DeGiorgi.closedBall_twoMul_subset_unitBall_of_mem_halfBall
    {x₀ z : E} {s : ℝ}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ))
    (hs : 0 < s)
    (hsub : Metric.closedBall z s ⊆ Metric.ball x₀ (1 / 5 : ℝ)) :
    Metric.closedBall z (2 * s) ⊆ Metric.ball (0 : E) 1 := by sorry

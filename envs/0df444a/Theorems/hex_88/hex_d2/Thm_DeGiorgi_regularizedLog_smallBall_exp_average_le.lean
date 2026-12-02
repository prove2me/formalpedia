-- Prove2me | Theorems.hex_88.hex_d2.Thm_DeGiorgi_regularizedLog_smallBall_exp_average_le
-- name    : DeGiorgi.regularizedLog_smallBall_exp_average_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:33.694748+00:00
-- url     : https://prove2.me/theorems/88d2702a-f19c-5d86-9cb3-4f1cd1d5ff85
-- title:
--   De Giorgi: regularized Log small Ball exp average le
-- statement:
--   The De Giorgi construction uses the regularized Log small Ball exp average le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1276-L1660
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1276-L1660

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
set_option maxHeartbeats 800000

theorem DeGiorgi.regularizedLog_smallBall_exp_average_le
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε)
    {x₀ : E}
    (hx₀ : x₀ ∈ Metric.closedBall (0 : E) (1 / 2 : ℝ)) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    let p := c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)
    IntegrableOn
      (fun z => Real.exp (p * |v z - ⨍ y in Metric.ball x₀ (1 / 48 : ℝ), v y ∂volume|))
      (Metric.ball x₀ (1 / 48 : ℝ)) volume ∧
    (⨍ z in Metric.ball x₀ (1 / 48 : ℝ),
      Real.exp (p * |v z - ⨍ y in Metric.ball x₀ (1 / 48 : ℝ), v y ∂volume|) ∂volume)
      ≤ 1 + C_JN d := by sorry

-- Prove2me | Theorems.hex_aa.hex_9d.Thm_DeGiorgi_regularizedLogMeasurable_ball_meanOscillation
-- name    : DeGiorgi.regularizedLogMeasurable_ball_meanOscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:47.907899+00:00
-- url     : https://prove2.me/theorems/aa9d4b53-c21f-5094-8500-b4305a13c605
-- title:
--   De Giorgi: regularized Log Measurable ball mean Oscillation
-- statement:
--   The De Giorgi construction uses the regularized Log Measurable ball mean Oscillation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1037-L1097
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1037-L1097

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

theorem DeGiorgi.regularizedLogMeasurable_ball_meanOscillation
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {x₀ : E} {R : ℝ} (hR : 0 < R)
    (hsub : Metric.closedBall x₀ R ⊆ Metric.ball (0 : E) 1)
    {ε : ℝ} (hε : 0 < ε) :
    let v := regularizedLogMeasurable (A := A) hu_pos hsuper hε
    (⨍ x in Metric.ball x₀ (R / 2 : ℝ),
        |v x - ⨍ y in Metric.ball x₀ (R / 2 : ℝ), v y ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by sorry

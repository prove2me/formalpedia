-- Prove2me | Theorems.hex_95.hex_97.Thm_DeGiorgi_regularizedLog_unit_halfBall_meanOscillation
-- name    : DeGiorgi.regularizedLog_unit_halfBall_meanOscillation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:30.377871+00:00
-- url     : https://prove2.me/theorems/9597170b-673b-57b8-9f81-5cf3c9ab01fe
-- title:
--   De Giorgi: regularized Log unit half Ball mean Oscillation
-- statement:
--   The De Giorgi construction uses the regularized Log unit half Ball mean Oscillation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L331-L573
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L331-L573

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

theorem DeGiorgi.regularizedLog_unit_halfBall_meanOscillation
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    let v := regularizedLogFun (u := u) hε
    (⨍ x in Metric.ball (0 : E) (1 / 2 : ℝ),
        |v x - ⨍ y in Metric.ball (0 : E) (1 / 2 : ℝ), v y ∂volume| ∂volume) ≤
      c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2) := by sorry

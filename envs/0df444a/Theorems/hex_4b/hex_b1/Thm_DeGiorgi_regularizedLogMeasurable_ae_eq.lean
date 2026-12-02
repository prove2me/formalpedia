-- Prove2me | Theorems.hex_4b.hex_b1.Thm_DeGiorgi_regularizedLogMeasurable_ae_eq
-- name    : DeGiorgi.regularizedLogMeasurable_ae_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:12.239265+00:00
-- url     : https://prove2.me/theorems/4bb1efdd-48c5-5760-aff1-f3317bc6cef3
-- title:
--   De Giorgi: regularized Log Measurable ae eq
-- statement:
--   The De Giorgi construction uses the regularized Log Measurable ae eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1004-L1014
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L1004-L1014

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

theorem DeGiorgi.regularizedLogMeasurable_ae_eq
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    regularizedLogFun (u := u) hε =ᵐ[volume.restrict (Metric.ball (0 : E) 1)]
      regularizedLogMeasurable (A := A) hu_pos hsuper hε := by sorry

-- Prove2me | Theorems.hex_68.hex_7b.Thm_DeGiorgi_regularizedLogMeasurable_measurable
-- name    : DeGiorgi.regularizedLogMeasurable_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:17.876426+00:00
-- url     : https://prove2.me/theorems/687b345a-89fc-5113-b3b5-f4fbf48ebc53
-- title:
--   De Giorgi: regularized Log Measurable measurable
-- statement:
--   The De Giorgi construction uses the regularized Log Measurable measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L993-L1002
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L993-L1002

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

theorem DeGiorgi.regularizedLogMeasurable_measurable
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Metric.ball (0 : E) 1, 0 < u x)
    (hsuper : IsSupersolution A.1 u)
    {ε : ℝ} (hε : 0 < ε) :
    Measurable (regularizedLogMeasurable (A := A) hu_pos hsuper hε) := by sorry

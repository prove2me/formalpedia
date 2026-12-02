-- Prove2me | Theorems.hex_99.hex_d5.Thm_DeGiorgi_c_crossover_mul_bmo_le_half
-- name    : DeGiorgi.c_crossover_mul_bmo_le_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:29.937571+00:00
-- url     : https://prove2.me/theorems/99d557bf-9466-5292-9431-9040b94b2e6d
-- title:
--   De Giorgi: c crossover mul bmo le half
-- statement:
--   The De Giorgi construction uses the c crossover mul bmo le half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L731-L776
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L731-L776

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

theorem DeGiorgi.c_crossover_mul_bmo_le_half
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1)) :
    (c_crossover' d / A.1.Λ ^ ((1 : ℝ) / 2)) * C_JN d *
        (c_crossover_bmo_scale d * A.1.Λ ^ ((1 : ℝ) / 2)) ≤
      1 / 2 := by sorry

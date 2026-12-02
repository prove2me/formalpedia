-- Prove2me | Theorems.hex_7d.hex_e9.Thm_DeGiorgi_crossover_bmo_scale_nonneg
-- name    : DeGiorgi.crossover_bmo_scale_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:09.359089+00:00
-- url     : https://prove2.me/theorems/7de98b00-fb7d-5f8c-9ccd-3e21990fb971
-- title:
--   De Giorgi: crossover bmo scale nonneg
-- statement:
--   The De Giorgi construction uses the crossover bmo scale nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L664-L701
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L664-L701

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

theorem DeGiorgi.crossover_bmo_scale_nonneg : 0 ≤ c_crossover_bmo_scale d := by sorry

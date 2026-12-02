-- Prove2me | Theorems.hex_7f.hex_09.Thm_DeGiorgi_crossover_abs_rpow_neg_eq_abs_inv_rpow
-- name    : DeGiorgi.crossover_abs_rpow_neg_eq_abs_inv_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:12.45357+00:00
-- url     : https://prove2.me/theorems/7f09b936-fa3c-533c-b27f-5fb9d421a38b
-- title:
--   De Giorgi: crossover abs rpow neg eq abs inv rpow
-- statement:
--   The De Giorgi construction uses the crossover abs rpow neg eq abs inv rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L721-L729
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L721-L729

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

theorem DeGiorgi.crossover_abs_rpow_neg_eq_abs_inv_rpow
    {a p : ℝ} (ha : 0 < a) :
    |a| ^ (-p) = |a⁻¹| ^ p := by sorry

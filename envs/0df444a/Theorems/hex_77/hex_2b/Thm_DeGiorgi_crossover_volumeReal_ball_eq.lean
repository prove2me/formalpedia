-- Prove2me | Theorems.hex_77.hex_2b.Thm_DeGiorgi_crossover_volumeReal_ball_eq
-- name    : DeGiorgi.crossover_volumeReal_ball_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:34:09.639444+00:00
-- url     : https://prove2.me/theorems/772bd406-ebbd-5e85-8f5f-e4291a03680e
-- title:
--   De Giorgi: crossover volume Real ball eq
-- statement:
--   The De Giorgi construction uses the crossover volume Real ball eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L98-L108
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L98-L108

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

theorem DeGiorgi.crossover_volumeReal_ball_eq
    (x : E) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) =
      r ^ d * volume.real (Metric.ball (0 : E) 1) := by sorry

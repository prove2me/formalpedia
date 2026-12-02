-- Prove2me | Theorems.hex_56.hex_99.Thm_DeGiorgi_crossoverUnitBallCutoffFDerivBound_spec
-- name    : DeGiorgi.crossoverUnitBallCutoffFDerivBound_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:35:39.41703+00:00
-- url     : https://prove2.me/theorems/5699026f-1ff7-5f5b-867b-fca071867ff0
-- title:
--   De Giorgi: crossover Unit Ball Cutoff FDeriv Bound spec
-- statement:
--   The De Giorgi construction uses the crossover Unit Ball Cutoff FDeriv Bound spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L90-L96
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/ExponentialIntegrability.lean#L90-L96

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
omit [NeZero d]

theorem DeGiorgi.crossoverUnitBallCutoffFDerivBound_spec :
    0 ≤ crossoverUnitBallCutoffFDerivBound (d := d) ∧
      ∀ x,
        ‖fderiv ℝ (crossoverUnitBallCutoff (d := d)) x‖ ≤
          crossoverUnitBallCutoffFDerivBound (d := d) := by sorry

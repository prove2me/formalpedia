-- Prove2me | Theorems.hex_93.hex_c6.Thm_DeGiorgi_crossover_average_rescale_ball_radius
-- name    : DeGiorgi.crossover_average_rescale_ball_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:24:08.12114+00:00
-- url     : https://prove2.me/theorems/93c6301d-f476-50c9-a51b-66934ac3b787
-- title:
--   De Giorgi: crossover average rescale ball radius
-- statement:
--   The De Giorgi construction uses the crossover average rescale ball radius property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LocalIntegrability.lean#L236-L253
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LocalIntegrability.lean#L236-L253

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_87.hex_4f.Def_DeGiorgi_SobolevPoincare
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.crossover_average_rescale_ball_radius
    {x₀ : E} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) (f : E → ℝ) :
    ⨍ z in Metric.ball (0 : E) ρ, f (x₀ + R • z) ∂volume =
      ⨍ y in Metric.ball x₀ (R * ρ), f y ∂volume := by sorry

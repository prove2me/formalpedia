-- Prove2me | Theorems.hex_a3.hex_b0.Thm_DeGiorgi_smooth_unitBallExtension_W1p_estimate
-- name    : DeGiorgi.smooth_unitBallExtension_W1p_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:07:58.539965+00:00
-- url     : https://prove2.me/theorems/a3b0d6c4-1c09-581b-9a12-63841e500a16
-- title:
--   De Giorgi: smooth unit Ball Extension W1p estimate
-- statement:
--   The De Giorgi construction uses the smooth unit Ball Extension W1p estimate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L219-L233
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L219-L233

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.smooth_unitBallExtension_W1p_estimate
    {p : ℝ} (hp : 1 ≤ p) {u : E → ℝ} (hu : ContDiff ℝ 1 u) :
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal |unitBallExtension (d := d) u x|) ^ p ∂volume)
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume
    ∧
    (∫⁻ x in Metric.ball (0 : E) 2,
        (ENNReal.ofReal ‖fderiv ℝ (unitBallExtension (d := d) u) x‖) ^ p ∂volume)
      ≤ (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) +
        ENNReal.ofReal ((2 : ℝ) ^ (2 * d)) * (2 : ℝ≥0∞) ^ (p - 1) *
          (∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x|) ^ p ∂volume +
           ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal ‖fderiv ℝ u x‖) ^ p ∂volume) := by sorry

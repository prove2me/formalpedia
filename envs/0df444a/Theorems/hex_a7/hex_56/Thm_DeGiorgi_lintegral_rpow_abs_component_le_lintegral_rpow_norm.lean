-- Prove2me | Theorems.hex_a7.hex_56.Thm_DeGiorgi_lintegral_rpow_abs_component_le_lintegral_rpow_norm
-- name    : DeGiorgi.lintegral_rpow_abs_component_le_lintegral_rpow_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:17:44.340961+00:00
-- url     : https://prove2.me/theorems/a756bd9a-e9a2-5c65-b436-55bbe8b13ce0
-- title:
--   De Giorgi: lintegral rpow abs component le lintegral rpow norm
-- statement:
--   Lintegral component bound: ∫ |F · i|^p ≤ ∫ ‖F‖^p. Uses lintegral_mono.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1368-L1376
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/SmoothApproximation.lean#L1368-L1376

import Definitions.hex_31.hex_c6.Def_DeGiorgi_BallExtension_ApproximationControl
import Definitions.hex_e5.hex_f1.Def_DeGiorgi_BallExtension_SmoothApproximation
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
open SmoothApproximationInternal
omit [NeZero d]
set_option maxHeartbeats 800000

theorem DeGiorgi.lintegral_rpow_abs_component_le_lintegral_rpow_norm
    {p : ℝ} (hp : 0 < p) {F : E → E} (i : Fin d) {μ : Measure E} :
    ∫⁻ x, (ENNReal.ofReal |F x i|) ^ p ∂μ ≤
      ∫⁻ x, (ENNReal.ofReal ‖F x‖) ^ p ∂μ := by sorry

-- Prove2me | Theorems.hex_c1.hex_e2.Thm_HumanVerification_CauchyCrofton_add_ball_subset_of_smul
-- name    : HumanVerification.CauchyCrofton.add_ball_subset_of_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:54:00.060515+00:00
-- url     : https://prove2.me/theorems/c1e2d210-3b01-49e9-94e5-6b30c803c2ea
-- title:
--   Cauchy Crofton: add ball subset of smul
-- statement:
--   A shrunken copy of `K` stays inside `K` together with a uniform ball.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonApproximation.lean#L206-L229
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonApproximation.lean#L206-L229

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.add_ball_subset_of_smul {K : Body} {ρ : ℝ}
    (hball : Metric.ball (0 : Point2) ρ ⊆ (K : Set Point2))
    {r : ℝ} (hr : 1 < r) {x : Point2} (hx : x ∈ r⁻¹ • (K : Set Point2))
    {y : Point2} (hy : ‖y - x‖ < (1 - r⁻¹) * ρ) : y ∈ (K : Set Point2) := by sorry

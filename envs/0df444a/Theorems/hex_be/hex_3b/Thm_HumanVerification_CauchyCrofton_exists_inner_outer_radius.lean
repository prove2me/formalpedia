-- Prove2me | Theorems.hex_be.hex_3b.Thm_HumanVerification_CauchyCrofton_exists_inner_outer_radius
-- name    : HumanVerification.CauchyCrofton.exists_inner_outer_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:50:41.485861+00:00
-- url     : https://prove2.me/theorems/be3b5229-724e-578f-b54d-ad74c4365784
-- title:
--   Cauchy Crofton: exists inner outer radius
-- statement:
--   Inner and outer radii of a convex body with the origin in its interior.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonApproximation.lean#L196-L203
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/PolygonApproximation.lean#L196-L203

import Definitions.hex_ee.hex_ae.Def_HumanVerification_CauchyCrofton_CyclicPolygon
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.exists_inner_outer_radius (K : Body) (h0 : (0 : Point2) ∈ interior (K : Set Point2)) :
    ∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ Metric.ball (0 : Point2) ρ ⊆ (K : Set Point2) ∧
      (K : Set Point2) ⊆ Metric.closedBall (0 : Point2) R := by sorry

-- Prove2me | Theorems.hex_79.hex_e7.Thm_HumanVerification_CauchyCrofton_hausdorffPerimeter_eq_cauchyPerimeter
-- name    : HumanVerification.CauchyCrofton.hausdorffPerimeter_eq_cauchyPerimeter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:11:05.654608+00:00
-- url     : https://prove2.me/theorems/79e77186-d19c-5f48-b1a7-61bd0f04beb8
-- title:
--   Cauchy Crofton: hausdorff Perimeter eq cauchy Perimeter
-- statement:
--   **Cauchy–Crofton.** The one-dimensional Hausdorff measure of the boundary of a planar
--   compact convex body with nonempty interior equals its Cauchy width-integral perimeter.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Theorem.lean#L88-L91
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Theorem.lean#L88-L91

import Definitions.hex_0f.hex_cc.Def_HumanVerification_CauchyCrofton_PolygonCauchy
import Definitions.hex_a5.hex_31.Def_HumanVerification_CauchyCrofton_PolygonApproximation
import Definitions.hex_ae.hex_1c.Def_HumanVerification_CauchyCrofton_HausdorffMonotonicity
import Definitions.hex_4f.hex_03.Def_HumanVerification_CauchyCroftonStatement
import Definitions.hex_14.hex_29.Def_HumanVerification_CauchyCrofton_Theorem
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton

theorem HumanVerification.CauchyCrofton.hausdorffPerimeter_eq_cauchyPerimeter (K : NRR.Geometry.ConvexBody Point2) :
    (μH[1] : Measure Point2) (frontier (K : Set Point2))
      = ENNReal.ofReal (NRR.Geometry.ConvexBody.perimeter K) := by sorry

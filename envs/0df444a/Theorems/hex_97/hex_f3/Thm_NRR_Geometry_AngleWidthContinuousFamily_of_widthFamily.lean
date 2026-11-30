-- Prove2me | Theorems.hex_97.hex_f3.Thm_NRR_Geometry_AngleWidthContinuousFamily_of_widthFamily
-- name    : NRR.Geometry.AngleWidthContinuousFamily.of_widthFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:25:12.371074+00:00
-- url     : https://prove2.me/theorems/97f31e5a-7c99-5430-a272-5eef68941fc3
-- title:
--   Angle Width Continuous Family: of width Family
-- statement:
--   **From a width-continuous family.** If `(a, u) ↦ w_{K a}(u)` is jointly continuous, then so is
--   its restriction to the angle parameterization `(a, θ) ↦ w_{K a}(circleVec θ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L77-L80
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L77-L80

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.AngleWidthContinuousFamily.of_widthFamily
    {K : α → ConvexBody Plane} (hK : WidthContinuousFamily K) :
    AngleWidthContinuousFamily K := by sorry

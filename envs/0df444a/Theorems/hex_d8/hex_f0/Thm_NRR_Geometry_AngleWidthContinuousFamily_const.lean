-- Prove2me | Theorems.hex_d8.hex_f0.Thm_NRR_Geometry_AngleWidthContinuousFamily_const
-- name    : NRR.Geometry.AngleWidthContinuousFamily.const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:46.511129+00:00
-- url     : https://prove2.me/theorems/d8f0c905-1d95-5442-979f-3ea3122363b8
-- title:
--   Angle Width Continuous Family: const
-- statement:
--   **Constant family.** A constant family has a continuous angle-width integrand.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L71-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L71-L73

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Theorems.hex_89.hex_44.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_const
import Theorems.hex_b9.hex_0b.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_const

set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.AngleWidthContinuousFamily.const (K : ConvexBody Plane) :
    AngleWidthContinuousFamily (fun _ : α => K) := by sorry

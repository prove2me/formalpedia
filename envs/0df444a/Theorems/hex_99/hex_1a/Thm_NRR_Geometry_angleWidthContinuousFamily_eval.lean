-- Prove2me | Theorems.hex_99.hex_1a.Thm_NRR_Geometry_angleWidthContinuousFamily_eval
-- name    : NRR.Geometry.angleWidthContinuousFamily_eval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:28:47.927628+00:00
-- url     : https://prove2.me/theorems/991ad712-b0fd-5b62-9112-4573922375ff
-- title:
--   Geometry: angle Width Continuous Family eval
-- statement:
--   **Evaluation.** Unfolding the predicate: joint continuity of `(a, θ) ↦ w_{K a}(circleVec θ)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L65-L68
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterContinuity.lean#L65-L68

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory _root_.NRR.Geometry.ConvexBody
variable {α : Type*} [TopologicalSpace α]

theorem NRR.Geometry.angleWidthContinuousFamily_eval
    {K : α → ConvexBody Plane} (hK : AngleWidthContinuousFamily K) :
    Continuous fun p : α × ℝ => widthFunction (K p.1) (circleVec p.2) := by sorry

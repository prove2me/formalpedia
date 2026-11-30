-- Prove2me | Theorems.hex_c2.hex_f1.Thm_NRR_Geometry_ConvexBody_widthFunction_pos
-- name    : NRR.Geometry.ConvexBody.widthFunction_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:19:02.624053+00:00
-- url     : https://prove2.me/theorems/c2f1b3a9-61a4-5de1-81de-d529e6d55b77
-- title:
--   Convex Body: width Function pos
-- statement:
--   **Positive width.** A convex body (which has nonempty interior) has strictly positive width
--   in every nonzero direction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L51-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L51-L72

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.ConvexBody.widthFunction_pos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) {u : E} (hu : u ≠ 0) :
    0 < widthFunction K u := by sorry

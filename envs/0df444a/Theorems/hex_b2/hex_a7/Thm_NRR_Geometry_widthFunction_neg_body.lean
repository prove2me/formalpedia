-- Prove2me | Theorems.hex_b2.hex_a7.Thm_NRR_Geometry_widthFunction_neg_body
-- name    : NRR.Geometry.widthFunction_neg_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:00:17.916384+00:00
-- url     : https://prove2.me/theorems/b2a752c1-2eaf-5b15-ad83-615e207d7212
-- title:
--   Geometry: width Function neg body
-- statement:
--   **Reflection of the width function.** The width of the reflected body `-K` equals the width
--   of `K` in every direction: `w_{-K}(u) = w_K(u)`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L47-L52
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterTransform.lean#L47-L52

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.widthFunction_neg_body
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) :
    ConvexBody.widthFunction K.neg u = ConvexBody.widthFunction K u := by sorry

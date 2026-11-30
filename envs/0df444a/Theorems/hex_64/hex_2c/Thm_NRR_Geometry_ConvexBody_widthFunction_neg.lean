-- Prove2me | Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
-- name    : NRR.Geometry.ConvexBody.widthFunction_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:54.779774+00:00
-- url     : https://prove2.me/theorems/642c213b-5a5f-56ca-8fef-9abec9a37480
-- title:
--   Convex Body: width Function neg
-- statement:
--   **Evenness.** The width function is invariant under negation of the direction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L51-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L51-L54

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.widthFunction_neg (K : ConvexBody E) (u : E) :
    widthFunction K (-u) = widthFunction K u := by sorry

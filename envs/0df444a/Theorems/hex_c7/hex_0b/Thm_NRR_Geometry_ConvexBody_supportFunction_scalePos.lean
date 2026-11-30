-- Prove2me | Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
-- name    : NRR.Geometry.ConvexBody.supportFunction_scalePos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:50:07.186156+00:00
-- url     : https://prove2.me/theorems/c70bbcd9-8af4-55d7-9a8c-8832da383dbe
-- title:
--   Convex Body: support Function scale Pos
-- statement:
--   **Positive scaling.** `h_{r K}(u) = r · h_K(u)` for `0 < r`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L134-L152
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L134-L152

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_scalePos
    (K : ConvexBody E) {r : ℝ} (hr : 0 < r) (u : E) :
    supportFunction (K.scalePos r hr) u =
      r * supportFunction K u := by sorry

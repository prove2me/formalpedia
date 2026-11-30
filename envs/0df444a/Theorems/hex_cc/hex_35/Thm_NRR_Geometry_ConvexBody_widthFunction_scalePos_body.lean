-- Prove2me | Theorems.hex_cc.hex_35.Thm_NRR_Geometry_ConvexBody_widthFunction_scalePos_body
-- name    : NRR.Geometry.ConvexBody.widthFunction_scalePos_body
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:51:05.433056+00:00
-- url     : https://prove2.me/theorems/cc350262-3409-5a9e-a4d5-6a4efb55413d
-- title:
--   Convex Body: width Function scale Pos body
-- statement:
--   **Positive scaling of the body.** `w_{rK}(u) = r · w_K(u)` for `0 < r`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L48-L53
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L48-L53

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.widthFunction_scalePos_body
    (K : ConvexBody E) {r : ℝ} (hr : 0 < r) (u : E) :
    widthFunction (K.scalePos r hr) u =
      r * widthFunction K u := by sorry

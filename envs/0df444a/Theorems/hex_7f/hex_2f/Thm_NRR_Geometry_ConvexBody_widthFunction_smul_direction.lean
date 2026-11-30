-- Prove2me | Theorems.hex_7f.hex_2f.Thm_NRR_Geometry_ConvexBody_widthFunction_smul_direction
-- name    : NRR.Geometry.ConvexBody.widthFunction_smul_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:11:41.312197+00:00
-- url     : https://prove2.me/theorems/7f2f6579-8968-5d22-bfc9-7e4b38a201e1
-- title:
--   Convex Body: width Function smul direction
-- statement:
--   **Direction scaling.** `w_K(c u) = |c| · w_K(u)` for any real `c`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L56-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean#L56-L64

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.widthFunction_smul_direction
    (K : ConvexBody E) (c : ℝ) (u : E) :
    widthFunction K (c • u) = |c| * widthFunction K u := by sorry

-- Prove2me | Theorems.hex_b9.hex_04.Thm_NRR_Geometry_ConvexBody_supportFunction_congr
-- name    : NRR.Geometry.ConvexBody.supportFunction_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:45.573836+00:00
-- url     : https://prove2.me/theorems/b904ba36-16e3-5e9f-a6ee-95d6cee881a9
-- title:
--   Convex Body: support Function congr
-- statement:
--   **Extensionality compatibility.** The support function only depends on the carrier set.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L102-L104
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L102-L104

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.supportFunction_congr {K L : ConvexBody E} (h : (K : Set E) = (L : Set E)) (u : E) :
    supportFunction K u = supportFunction L u := by sorry

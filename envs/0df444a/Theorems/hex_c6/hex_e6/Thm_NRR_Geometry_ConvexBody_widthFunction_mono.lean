-- Prove2me | Theorems.hex_c6.hex_e6.Thm_NRR_Geometry_ConvexBody_widthFunction_mono
-- name    : NRR.Geometry.ConvexBody.widthFunction_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:42.319932+00:00
-- url     : https://prove2.me/theorems/c6e688a7-e278-4f9c-afae-e3d934210630
-- title:
--   Convex Body: width Function mono
-- statement:
--   **Monotonicity.** A larger body has a larger width in every direction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L72-L76
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean#L72-L76

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.widthFunction_mono {K L : ConvexBody E}
    (hKL : (K : Set E) ⊆ (L : Set E)) (u : E) :
    widthFunction K u ≤ widthFunction L u := by sorry

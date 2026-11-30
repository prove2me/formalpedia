-- Prove2me | Theorems.hex_52.hex_6b.Thm_NRR_Geometry_ConvexBody_supportFunction_mono
-- name    : NRR.Geometry.ConvexBody.supportFunction_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:45.581385+00:00
-- url     : https://prove2.me/theorems/526b24e6-ba49-4b13-8102-5357aec7531b
-- title:
--   Convex Body: support Function mono
-- statement:
--   **Monotonicity.** A larger body has a larger support function in every direction.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L99-L105
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L99-L105

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_mono
    {K L : ConvexBody E}
    (hKL : (K : Set E) ⊆ (L : Set E)) (u : E) :
    supportFunction K u ≤ supportFunction L u := by sorry

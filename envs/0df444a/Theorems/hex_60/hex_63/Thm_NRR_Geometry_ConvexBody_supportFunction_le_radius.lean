-- Prove2me | Theorems.hex_60.hex_63.Thm_NRR_Geometry_ConvexBody_supportFunction_le_radius
-- name    : NRR.Geometry.ConvexBody.supportFunction_le_radius
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:53:06.846724+00:00
-- url     : https://prove2.me/theorems/60634a9e-45ae-5b52-a6eb-b5cbf8deee25
-- title:
--   Convex Body: support Function le radius
-- statement:
--   **Radius bound.** If every point of `K` has norm at most `R`, then `h_K(u) ≤ R ‖u‖`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L194-L201
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionBasic.lean#L194-L201

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem NRR.Geometry.ConvexBody.supportFunction_le_radius
    (K : ConvexBody E) {R : ℝ}
    (hR : ∀ x ∈ (K : Set E), ‖x‖ ≤ R) (u : E) :
    supportFunction K u ≤ R * ‖u‖ := by sorry

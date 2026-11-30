-- Prove2me | Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
-- name    : NRR.Geometry.ConvexBody.inner_le_supportFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:31:01.98615+00:00
-- url     : https://prove2.me/theorems/93a80bb9-6d19-5453-8c71-080bd865ddfc
-- title:
--   Convex Body: inner le support Function
-- statement:
--   **Upper bound.** Every inner product `⟪x, u⟫` for `x ∈ K` is at most the support function.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L85-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L85-L90

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.inner_le_supportFunction (K : ConvexBody E) {x u : E} (hx : x ∈ (K : Set E)) :
    (inner ℝ x u : ℝ) ≤ supportFunction K u := by sorry

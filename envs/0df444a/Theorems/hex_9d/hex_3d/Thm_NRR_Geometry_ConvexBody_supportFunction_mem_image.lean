-- Prove2me | Theorems.hex_9d.hex_3d.Thm_NRR_Geometry_ConvexBody_supportFunction_mem_image
-- name    : NRR.Geometry.ConvexBody.supportFunction_mem_image
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:55:28.277058+00:00
-- url     : https://prove2.me/theorems/9d3d158a-c50a-41b0-b76c-b1c03c9f9181
-- title:
--   Convex Body: support Function mem image
-- statement:
--   The support function lies in the image, i.e. is attained as an inner product.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L79-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L79-L82

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.supportFunction_mem_image (K : ConvexBody E) (u : E) :
    supportFunction K u ∈ ((fun x : E => (inner ℝ x u : ℝ)) '' (K : Set E)) := by sorry

-- Prove2me | Theorems.hex_b9.hex_10.Thm_NRR_Geometry_ConvexBody_supportFunction_eq_sSup
-- name    : NRR.Geometry.ConvexBody.supportFunction_eq_sSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:36.992184+00:00
-- url     : https://prove2.me/theorems/b910843e-45f6-54c1-bf02-ad79694a6c1b
-- title:
--   Convex Body: support Function eq s Sup
-- statement:
--   Unfolding lemma: the support function is the supremum of the inner products over `K`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L52-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean#L52-L54

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem NRR.Geometry.ConvexBody.supportFunction_eq_sSup (K : ConvexBody E) (u : E) :
    supportFunction K u = sSup ((fun x : E => (inner ℝ x u : ℝ)) '' (K : Set E)) := by sorry

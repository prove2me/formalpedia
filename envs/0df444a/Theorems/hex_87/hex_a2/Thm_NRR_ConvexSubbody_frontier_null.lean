-- Prove2me | Theorems.hex_87.hex_a2.Thm_NRR_ConvexSubbody_frontier_null
-- name    : NRR.ConvexSubbody.frontier_null
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:01:43.296536+00:00
-- url     : https://prove2.me/theorems/87a28a3e-c95b-5408-8309-423f0ca15d14
-- title:
--   Convex Subbody: frontier null
-- statement:
--   The frontier of a convex subbody carrier is Lebesgue-null. This holds for arbitrary subbodies,
--   including lower-dimensional ones, via `Convex.addHaar_frontier`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/BoundaryNull.lean#L28-L30
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/BoundaryNull.lean#L28-L30

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.frontier_null (C : ConvexSubbody K) :
    volume (frontier (C.body : Set Plane)) = 0 := by sorry

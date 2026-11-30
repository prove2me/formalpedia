-- Prove2me | Theorems.hex_58.hex_5d.Thm_NRR_ConvexSubbody_area_nonneg
-- name    : NRR.ConvexSubbody.area_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:20:53.789218+00:00
-- url     : https://prove2.me/theorems/585d0ff3-cca6-5c8a-9f9c-adbb2d76d25a
-- title:
--   Convex Subbody: area nonneg
-- statement:
--   The area of a subbody is nonnegative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L77-L79
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L77-L79

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_af.hex_28.Thm_NRR_Geometry_ConvexBody_area_nonneg

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.area_nonneg (C : ConvexSubbody K) :
    0 ≤ C.area := by sorry

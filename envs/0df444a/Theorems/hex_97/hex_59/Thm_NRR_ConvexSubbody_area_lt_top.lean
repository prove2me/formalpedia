-- Prove2me | Theorems.hex_97.hex_59.Thm_NRR_ConvexSubbody_area_lt_top
-- name    : NRR.ConvexSubbody.area_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:30.27778+00:00
-- url     : https://prove2.me/theorems/97595591-1a21-54f9-b762-89aa812dcc62
-- title:
--   Convex Subbody: area lt top
-- statement:
--   The Lebesgue measure of a subbody is finite (its carrier is compact).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L82-L84
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L82-L84

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_95.hex_ab.Thm_NRR_Geometry_ConvexBody_area_lt_top

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.area_lt_top (C : ConvexSubbody K) :
    volume (C.body : Set Plane) < ⊤ := by sorry

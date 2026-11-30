-- Prove2me | Theorems.hex_85.hex_d9.Thm_NRR_ConvexSubbody_convex
-- name    : NRR.ConvexSubbody.convex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:55.159155+00:00
-- url     : https://prove2.me/theorems/85d91ced-f00b-4d27-b1d4-69f81fdb2d46
-- title:
--   Convex Subbody: convex
-- statement:
--   The carrier of a subbody is convex.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L62-L64
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L62-L64

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.convex (C : ConvexSubbody K) :
    Convex ℝ (C.body : Set Plane) := by sorry

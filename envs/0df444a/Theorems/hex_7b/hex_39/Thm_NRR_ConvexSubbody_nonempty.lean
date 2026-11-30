-- Prove2me | Theorems.hex_7b.hex_39.Thm_NRR_ConvexSubbody_nonempty
-- name    : NRR.ConvexSubbody.nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:24.000596+00:00
-- url     : https://prove2.me/theorems/7b399259-5777-44ab-bb16-3e35bc21d107
-- title:
--   Convex Subbody: nonempty
-- statement:
--   The carrier of a subbody is nonempty.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L72-L74
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/Basic.lean#L72-L74

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.nonempty (C : ConvexSubbody K) :
    (C.body : Set Plane).Nonempty := by sorry

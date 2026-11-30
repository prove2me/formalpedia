-- Prove2me | Theorems.hex_95.hex_ab.Thm_NRR_Geometry_ConvexBody_area_lt_top
-- name    : NRR.Geometry.ConvexBody.area_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:29.619564+00:00
-- url     : https://prove2.me/theorems/95ab1161-abbb-5b10-a06f-0fb658e4462f
-- title:
--   Convex Body: area lt top
-- statement:
--   The Lebesgue measure of a convex body is finite (its carrier is compact).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L91-L92
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L91-L92

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open MeasureTheory

theorem NRR.Geometry.ConvexBody.area_lt_top (K : ConvexBody Plane) : volume (K : Set Plane) < ⊤ := by sorry

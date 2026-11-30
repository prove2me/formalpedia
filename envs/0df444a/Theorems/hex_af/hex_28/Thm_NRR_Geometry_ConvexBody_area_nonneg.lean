-- Prove2me | Theorems.hex_af.hex_28.Thm_NRR_Geometry_ConvexBody_area_nonneg
-- name    : NRR.Geometry.ConvexBody.area_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:01:41.003841+00:00
-- url     : https://prove2.me/theorems/af282b09-cbad-4435-b9a3-64747f99e097
-- title:
--   Convex Body: area nonneg
-- statement:
--   The area of a convex body is nonnegative.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L95-L96
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L95-L96

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open MeasureTheory

theorem NRR.Geometry.ConvexBody.area_nonneg (K : ConvexBody Plane) : 0 ≤ K.area := by sorry

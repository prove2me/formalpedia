-- Prove2me | Theorems.hex_72.hex_1b.Thm_NRR_SolidConvexBody_area_pos_of_solid
-- name    : NRR.SolidConvexBody.area_pos_of_solid
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:19:23.455473+00:00
-- url     : https://prove2.me/theorems/721b5594-4163-4fa5-a1bf-b1277046dc33
-- title:
--   Solid Convex Body: area pos of solid
-- statement:
--   A solid convex body has strictly positive area, derived from the interior closed‑ball
--   theorem of the geometry layer (`exists_closedBall_subset`) and
--   `area_pos_of_contains_closedBall`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L136-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L136-L138

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR
open NRR.SolidConvexBody

theorem NRR.SolidConvexBody.area_pos_of_solid (K : SolidConvexBody) : 0 < K.toConvexBody.area := by sorry

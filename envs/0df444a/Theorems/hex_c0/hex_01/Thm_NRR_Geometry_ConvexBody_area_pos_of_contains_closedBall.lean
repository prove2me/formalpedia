-- Prove2me | Theorems.hex_c0.hex_01.Thm_NRR_Geometry_ConvexBody_area_pos_of_contains_closedBall
-- name    : NRR.Geometry.ConvexBody.area_pos_of_contains_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:17:10.321239+00:00
-- url     : https://prove2.me/theorems/c0014c7e-1204-5123-abc5-7b2439842bb2
-- title:
--   Convex Body: area pos of contains closed Ball
-- statement:
--   **Robust positivity.** If a convex body contains a closed ball of positive radius then it
--   has strictly positive area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L100-L110
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/ConvexBody.lean#L100-L110

import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
set_option autoImplicit true
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open MeasureTheory

theorem NRR.Geometry.ConvexBody.area_pos_of_contains_closedBall
    (K : ConvexBody Plane) {x : Plane} {r : ℝ}
    (hr : 0 < r)
    (hball : Metric.closedBall x r ⊆ (K : Set Plane)) :
    0 < K.area := by sorry

-- Prove2me | Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
-- name    : NRR.Geometry.circleVec_zero_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:23.285821+00:00
-- url     : https://prove2.me/theorems/4f5c4417-5f25-4b0f-8a4d-a123d438ba6d
-- title:
--   Geometry: circle Vec zero coord
-- statement:
--   First coordinate of `circleVec θ` is `cos θ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L49-L51
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L49-L51

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.circleVec_zero_coord (θ : ℝ) :
    circleVec θ 0 = Real.cos θ := by sorry

-- Prove2me | Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
-- name    : NRR.Geometry.circleVec_one_coord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:54:48.524607+00:00
-- url     : https://prove2.me/theorems/95d4008f-5b37-46e0-8fa4-366168ea6268
-- title:
--   Geometry: circle Vec one coord
-- statement:
--   Second coordinate of `circleVec θ` is `sin θ`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L54-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L54-L56

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.circleVec_one_coord (θ : ℝ) :
    circleVec θ 1 = Real.sin θ := by sorry

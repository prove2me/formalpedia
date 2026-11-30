-- Prove2me | Theorems.hex_93.hex_a7.Thm_NRR_Geometry_continuous_circleVec
-- name    : NRR.Geometry.continuous_circleVec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:55:18.200999+00:00
-- url     : https://prove2.me/theorems/93a74416-1afe-4ba5-8bfa-6162d360ab64
-- title:
--   Geometry: continuous circle Vec
-- statement:
--   The angle parameterization is continuous.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L73-L82
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean#L73-L82

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory

theorem NRR.Geometry.continuous_circleVec : Continuous circleVec := by sorry

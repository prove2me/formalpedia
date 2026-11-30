-- Prove2me | Theorems.hex_af.hex_62.Thm_NRR_Geometry_planarPerimeter_le_of_width_bound
-- name    : NRR.Geometry.planarPerimeter_le_of_width_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:36.749902+00:00
-- url     : https://prove2.me/theorems/af628aed-63ee-4d5b-9574-bb6d1dd2cdb1
-- title:
--   Geometry: planar Perimeter le of width bound
-- statement:
--   **Upper bound from a width bound.** If the width along every direction `circleVec θ`,
--   `θ ∈ [0, 2π]`, is bounded by `C`, then the planar perimeter is at most `π · C`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L38-L47
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterBasic.lean#L38-L47

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_le_of_width_bound
    (K : ConvexBody Plane) {C : ℝ}
    (hC : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      widthFunction K (circleVec θ) ≤ C) :
    planarPerimeter K ≤ (Real.pi) * C := by sorry

-- Prove2me | Theorems.hex_b9.hex_4e.Thm_NRR_Geometry_ConvexBody_perimeter_eq_integral_width
-- name    : NRR.Geometry.ConvexBody.perimeter_eq_integral_width
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:32:14.540565+00:00
-- url     : https://prove2.me/theorems/b94e6f50-560d-515a-989f-96f8039e3194
-- title:
--   Convex Body: perimeter eq integral width
-- statement:
--   **Cauchy's formula**: `perimeter K = ½ ∫₀^{2π} width_K(circleVec θ) dθ`, integrating over
--   unit directions parametrized by angle.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L39-L43
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/AreaPerimeter.lean#L39-L43

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.perimeter_eq_integral_width (K : ConvexBody Plane) :
    K.perimeter =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        K.width (Geometry.circleVec θ) := by sorry

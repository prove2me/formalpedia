-- Prove2me | Theorems.hex_b7.hex_1c.Thm_NRR_Geometry_planarPerimeter_eq_of_mutual_subset
-- name    : NRR.Geometry.planarPerimeter_eq_of_mutual_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:23:44.31705+00:00
-- url     : https://prove2.me/theorems/b71c7607-6633-55be-b0fc-ceac7478e890
-- title:
--   Geometry: planar Perimeter eq of mutual subset
-- statement:
--   **Equality from mutual inclusion.** If two convex bodies contain each other (as sets), their
--   planar perimeters coincide.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterMonotonicity.lean#L49-L54
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeterMonotonicity.lean#L49-L54

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody

theorem NRR.Geometry.planarPerimeter_eq_of_mutual_subset
    {K L : ConvexBody Plane}
    (hKL : (K : Set Plane) ⊆ (L : Set Plane))
    (hLK : (L : Set Plane) ⊆ (K : Set Plane)) :
    planarPerimeter K = planarPerimeter L := by sorry

-- Prove2me | Theorems.hex_6f.hex_77.Thm_NRR_Geometry_ConvexBody_volume_finiteHalfspaceIntersection_lt_top
-- name    : NRR.Geometry.ConvexBody.volume_finiteHalfspaceIntersection_lt_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:26:25.152139+00:00
-- url     : https://prove2.me/theorems/6f77ed6f-32e9-40ae-bed3-77d72052d90e
-- title:
--   Convex Body: volume finite Halfspace Intersection lt top
-- statement:
--   The measure of a finite halfspace intersection is finite.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L91-L94
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L91-L94

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
variable {ι : Type*}

theorem NRR.Geometry.ConvexBody.volume_finiteHalfspaceIntersection_lt_top
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) :
    volume (finiteHalfspaceIntersection K u c) < ⊤ := by sorry

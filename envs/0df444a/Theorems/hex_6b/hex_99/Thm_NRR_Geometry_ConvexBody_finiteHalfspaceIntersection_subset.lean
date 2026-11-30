-- Prove2me | Theorems.hex_6b.hex_99.Thm_NRR_Geometry_ConvexBody_finiteHalfspaceIntersection_subset
-- name    : NRR.Geometry.ConvexBody.finiteHalfspaceIntersection_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:37:22.26034+00:00
-- url     : https://prove2.me/theorems/6b997bfd-2153-5e85-b798-7240a3216d53
-- title:
--   Convex Body: finite Halfspace Intersection subset
-- statement:
--   A finite halfspace intersection is contained in the body.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L70-L73
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L70-L73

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

theorem NRR.Geometry.ConvexBody.finiteHalfspaceIntersection_subset
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) :
    finiteHalfspaceIntersection K u c ⊆ (K : Set Plane) := by sorry

-- Prove2me | Theorems.hex_57.hex_f1.Thm_NRR_Geometry_ConvexBody_measurableSet_finiteHalfspaceIntersection
-- name    : NRR.Geometry.ConvexBody.measurableSet_finiteHalfspaceIntersection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:37:48.93044+00:00
-- url     : https://prove2.me/theorems/57f1ff81-63ad-5026-8fd9-7d58bee49003
-- title:
--   Convex Body: measurable Set finite Halfspace Intersection
-- statement:
--   A finite halfspace intersection is measurable.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L83-L88
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L83-L88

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

theorem NRR.Geometry.ConvexBody.measurableSet_finiteHalfspaceIntersection [Countable ι]
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) :
    MeasurableSet (finiteHalfspaceIntersection K u c) := by sorry

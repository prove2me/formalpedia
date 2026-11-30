-- Prove2me | Theorems.hex_d1.hex_bd.Thm_NRR_Geometry_ConvexBody_continuous_finiteHalfspaceIntersectionArea_pi
-- name    : NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea_pi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:38:28.597227+00:00
-- url     : https://prove2.me/theorems/d1bde642-a390-5699-b3b1-bca240aa1f3c
-- title:
--   Convex Body: continuous finite Halfspace Intersection Area pi
-- statement:
--   The Convex Body construction uses the continuous finite Halfspace Intersection Area pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L100-L128
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L100-L128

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

theorem NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea_pi [Fintype ι]
    (K : ConvexBody Plane) (u : ι → Plane) (hu : ∀ i, u i ≠ 0) :
    Continuous fun f : ι → ℝ => finiteHalfspaceIntersectionArea K u f := by sorry

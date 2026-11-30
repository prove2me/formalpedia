-- Prove2me | Theorems.hex_c0.hex_af.Thm_NRR_Geometry_ConvexBody_continuous_finiteHalfspaceIntersectionArea
-- name    : NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:04:09.669288+00:00
-- url     : https://prove2.me/theorems/c0af460d-a9cf-5650-882f-983449853dfb
-- title:
--   Convex Body: continuous finite Halfspace Intersection Area
-- statement:
--   **Continuity of the finite fixed-normal moving-halfspace intersection area.** For fixed
--   nonzero normals `u` and continuously-moving offsets `c a`, the intersection area depends
--   continuously on `a`. The hypothesis `∀ i, u i ≠ 0` is necessary (see the module docstring).
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L133-L138
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L133-L138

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

theorem NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea
    {α : Type*} [TopologicalSpace α] [Fintype ι]
    (K : ConvexBody Plane) (u : ι → Plane) (hu : ∀ i, u i ≠ 0)
    (c : α → ι → ℝ) (hc : Continuous c) :
    Continuous fun a : α => finiteHalfspaceIntersectionArea K u (c a) := by sorry

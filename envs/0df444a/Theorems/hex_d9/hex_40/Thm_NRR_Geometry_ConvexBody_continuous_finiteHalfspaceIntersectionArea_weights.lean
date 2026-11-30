-- Prove2me | Theorems.hex_d9.hex_40.Thm_NRR_Geometry_ConvexBody_continuous_finiteHalfspaceIntersectionArea_weights
-- name    : NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea_weights
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:26:19.248327+00:00
-- url     : https://prove2.me/theorems/d9403b3c-4516-4686-ad1e-c48866c100a3
-- title:
--   Convex Body: continuous finite Halfspace Intersection Area weights
-- statement:
--   **Fallback / power-cell specialization.** Weights `w : Fin n → ℝ` moving the offsets of `m`
--   fixed-normal halfspaces yield a continuous restricted-intersection area.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L142-L146
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean#L142-L146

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

theorem NRR.Geometry.ConvexBody.continuous_finiteHalfspaceIntersectionArea_weights
    {m n : ℕ} (K : ConvexBody Plane) (u : Fin m → Plane) (hu : ∀ i, u i ≠ 0)
    (c : (Fin n → ℝ) → Fin m → ℝ) (hc : Continuous c) :
    Continuous fun w : Fin n → ℝ => finiteHalfspaceIntersectionArea K u (c w) := by sorry

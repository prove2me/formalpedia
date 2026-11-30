-- Prove2me | Theorems.hex_b9.hex_55.Thm_NRR_Geometry_ConvexBody_continuous_cutAreaLower_fixedNormal
-- name    : NRR.Geometry.ConvexBody.continuous_cutAreaLower_fixedNormal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:37:36.814052+00:00
-- url     : https://prove2.me/theorems/b9553b47-f24f-411e-92b9-f6bba73fcbb0
-- title:
--   Convex Body: continuous cut Area Lower fixed Normal
-- statement:
--   **Continuity of the lower fixed-normal cut area** in the threshold, for a nonzero normal.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutAreaContinuity.lean#L51-L77
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutAreaContinuity.lean#L51-L77

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.continuous_cutAreaLower_fixedNormal
    (K : ConvexBody Plane) (u : Plane) (hu : u ≠ 0) :
    Continuous fun c : ℝ => cutAreaLower K u c := by sorry

-- Prove2me | Theorems.hex_4e.hex_6c.Thm_NRR_Geometry_ConvexBody_interior_nonempty_of_convex_compact_positive_area
-- name    : NRR.Geometry.ConvexBody.interior_nonempty_of_convex_compact_positive_area
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:00:27.628853+00:00
-- url     : https://prove2.me/theorems/4e6c4ade-8944-5918-bc34-9b778f90a1e9
-- title:
--   Convex Body: interior nonempty of convex compact positive area
-- statement:
--   A compact convex planar set with positive area has nonempty interior.
--
--   The compactness hypothesis is not used; it is retained for a uniform interface.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PositiveAreaInterior.lean#L77-L90
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PositiveAreaInterior.lean#L77-L90

import Mathlib
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open scoped RealInnerProductSpace
open MeasureTheory
open NRR NRR.Geometry NRR.Geometry.ConvexBody

theorem NRR.Geometry.ConvexBody.interior_nonempty_of_convex_compact_positive_area
    {S : Set Plane}
    (hconv : Convex ℝ S)
    (hcomp : IsCompact S)
    (harea : 0 < (volume S).toReal) :
    (interior S).Nonempty := by sorry

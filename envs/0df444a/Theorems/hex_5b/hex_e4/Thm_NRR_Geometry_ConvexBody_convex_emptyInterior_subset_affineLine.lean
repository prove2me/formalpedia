-- Prove2me | Theorems.hex_5b.hex_e4.Thm_NRR_Geometry_ConvexBody_convex_emptyInterior_subset_affineLine
-- name    : NRR.Geometry.ConvexBody.convex_emptyInterior_subset_affineLine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:35:30.450054+00:00
-- url     : https://prove2.me/theorems/5be482ec-ec26-5368-9cb9-fbafa5b8ba86
-- title:
--   Convex Body: convex empty Interior subset affine Line
-- statement:
--   A compact convex planar set with empty interior is contained in an affine line
--   `{x | ⟪u, x⟫ = c}` with nonzero normal `u`.
--
--   The compactness hypothesis is not used; it is retained for a uniform interface.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PositiveAreaInterior.lean#L38-L72
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PositiveAreaInterior.lean#L38-L72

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

theorem NRR.Geometry.ConvexBody.convex_emptyInterior_subset_affineLine
    {S : Set Plane}
    (hconv : Convex ℝ S)
    (hcomp : IsCompact S)
    (hint : interior S = ∅) :
    ∃ u : Plane, ∃ c : ℝ, u ≠ 0 ∧ S ⊆ {x : Plane | ⟪u, x⟫ = c} := by sorry

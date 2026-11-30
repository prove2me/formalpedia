-- Prove2me | Theorems.hex_65.hex_61.Thm_NRR_ConvexSubbody_exists_separating_unit
-- name    : NRR.ConvexSubbody.exists_separating_unit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:29:04.606397+00:00
-- url     : https://prove2.me/theorems/65612f1e-ad22-5284-b19e-97d99eba58f4
-- title:
--   Convex Subbody: exists separating unit
-- statement:
--   The Convex Subbody construction uses the exists separating unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L41-L56
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/MembershipStability.lean#L41-L56

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}

theorem NRR.ConvexSubbody.exists_separating_unit {D : Set Plane} (hconv : Convex ℝ D)
    (hcomp : IsCompact D) (hne : D.Nonempty) {x : Plane} (hx : x ∉ D) :
    ∃ u : Plane, ‖u‖ = 1 ∧ ∀ y ∈ D, ⟪y, u⟫ ≤ ⟪x, u⟫ := by sorry

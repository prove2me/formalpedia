-- Prove2me | Theorems.hex_b6.hex_48.Thm_Scott1980_Neighborhood_isCompactFix_iff
-- name    : Scott1980.Neighborhood.isCompactFix_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:45:08.611296+00:00
-- url     : https://prove2.me/theorems/b64824af-1c40-5ace-bde5-80d274d4b9c9
-- title:
--   Neighborhood: is Compact Fix iff
-- statement:
--   **Exercise 8.14, the final question, answered exactly.** `y ∈ Fix(a)` is compact (i.e. is a
--   *finite element* of the fixed-point domain) **iff** `y = a(↑X)` for a single `E`-neighbourhood `X`.
--   The forward direction is a sandwich argument: `y` is the directed union of the compacts `a(↑X)`
--   (`X ∈ y`, `toElementMap_eq_iSupDirected_genFamily`), so compactness pulls out a single witness `X`
--   with `y ⊑ a(↑X)`; the reverse inequality `a(↑X) ⊑ y` is automatic since `X ∈ y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise814.lean#L392-L404
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise814.lean#L392-L404

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_72.hex_ee.Def_Scott1980_Neighborhood_Exercise814
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E} (h : IsClosureOperator a)

theorem Scott1980.Neighborhood.isCompactFix_iff (y : FixSet a) :
    IsCompactFix h y ↔ ∃ (X : Set α) (hX : E.mem X), y.1 = a.toElementMap (E.principal hX) := by sorry

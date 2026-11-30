-- Prove2me | Theorems.hex_cc.hex_ab.Thm_Scott1980_Neighborhood_toElementMap_sectionMap
-- name    : Scott1980.Neighborhood.toElementMap_sectionMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:00:26.705392+00:00
-- url     : https://prove2.me/theorems/ccab24d6-f502-446b-bee0-582a6def4906
-- title:
--   Neighborhood: to Element Map section Map
-- statement:
--   **Claim′.** `i` realizes `e.symm` at *every* element of `F`, not just the principal ones:
--   `i(w') = e.symm(w')` (as `E`-elements).
--
--   `≤`: `i(w') = ⋃_{X ∈ w'} i(↑X) = ⋃_{X ∈ w'} e.symm(↑X)`, and each `e.symm(↑X) ≤ e.symm(w')` by
--   `principal_le_of_mem` and monotonicity of `e.symm`.
--
--   `≥`: the family `c(X) := e.symm(↑X)` (`X ∈ w'`) is directed with sup exactly `i(w')` (`hS_eq`
--   below, "for free" from the membership formula), hence `a`-fixed (`toElementMap_iSupDirected_fixed`).
--   Algebraicity of `w'` in `F` reduces `w' ≤ e(i(w'))` to checking `↑X ≤ e(i(w'))` for each `X ∈ w'`,
--   which (applying `e.symm`) is exactly `c(X) ≤ i(w')` — true since `i(w')` is the sup of the `c`
--   family.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L265-L307
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L265-L307

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}
variable {β : Type u} {F : NeighborhoodSystem β} (e : FixSet a ≃o F.Element)

theorem Scott1980.Neighborhood.toElementMap_sectionMap (w' : F.Element) :
    (sectionMap e).toElementMap w' = (e.symm w').1 := by sorry

-- Prove2me | Theorems.hex_69.hex_f2.Thm_Scott1980_Neighborhood_mem_of_exists_rel_self
-- name    : Scott1980.Neighborhood.mem_of_exists_rel_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:23:20.170699+00:00
-- url     : https://prove2.me/theorems/69f2bfaa-e0c8-5b5a-90bf-9ce82322b96b
-- title:
--   Neighborhood: mem of exists rel self
-- statement:
--   **The "easy" (`⟸`) half of formula (ii), isolated.** Valid for **any** approximable map
--   `a : E → E` with **no hypothesis on `a` at all** — not even that `a` satisfies the rest of formula
--   (ii), let alone that it is a finitary projection. Pure monotonicity + up-closure: `↑X ≤ x`
--   (`principal_le_of_mem`) pushes `a`'s self-relation at `X` up to `x` (`toElementMap_mono`), and
--   `X ⊆ Y` finishes by up-closure. Isolated from `isFinitaryProjection_of_formula`'s own proof (where
--   it was the `←` branch of the `constructor`) because Exercise 8.27(b)(3) needs exactly this half,
--   unconditionally, for `a := piD d` — independently of whether the *rest* of formula (ii) holds.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L171-L178
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L171-L178

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.mem_of_exists_rel_self {a : ApproximableMap E E} (x : E.Element) {Y : Set α}
    (hYE : E.mem Y) {X : Set α} (hXx : x.mem X) (hXY : X ⊆ Y) (hXaX : a.rel X X) :
    (a.toElementMap x).mem Y := by sorry

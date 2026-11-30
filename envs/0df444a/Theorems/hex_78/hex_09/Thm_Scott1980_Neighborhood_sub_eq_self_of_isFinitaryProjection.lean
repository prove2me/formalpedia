-- Prove2me | Theorems.hex_78.hex_09.Thm_Scott1980_Neighborhood_sub_eq_self_of_isFinitaryProjection
-- name    : Scott1980.Neighborhood.sub_eq_self_of_isFinitaryProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:35:08.036912+00:00
-- url     : https://prove2.me/theorems/7809797b-fe8a-545b-af41-038454a7588e
-- title:
--   Neighborhood: sub eq self of is Finitary Projection
-- statement:
--   **The hard half of Theorem 8.6's range characterization, now unblocked by Theorem 8.5.** Every
--   finitary projection is a fixed point of `sub`: `⊇` is `sub_le`; `⊆` unwinds `X f Z` via
--   `rel_iff_mem_principal` into `Z ∈ f(↑X)`, and Theorem 8.5's formula
--   (`formula_of_isFinitaryProjection`) rewrites this as exactly `sub_rel`'s defining formula.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L160-L172
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L160-L172

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.sub_eq_self_of_isFinitaryProjection {f : ApproximableMap E E}
    (h : IsFinitaryProjection f) : sub f = f := by sorry

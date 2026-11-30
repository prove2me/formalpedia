-- Prove2me | Theorems.hex_8d.hex_83.Thm_Scott1980_Neighborhood_sub_eq_self_iff_isFinitaryProjection
-- name    : Scott1980.Neighborhood.sub_eq_self_iff_isFinitaryProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:41:33.086474+00:00
-- url     : https://prove2.me/theorems/8d83943c-51a0-58c7-8822-d47d560781f8
-- title:
--   Neighborhood: sub eq self iff is Finitary Projection
-- statement:
--   **Theorem 8.6's range characterization, in full.** `sub f = f ↔ f` is a finitary projection.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L175-L177
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L175-L177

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

theorem Scott1980.Neighborhood.sub_eq_self_iff_isFinitaryProjection {f : ApproximableMap E E} :
    sub f = f ↔ IsFinitaryProjection f := by sorry

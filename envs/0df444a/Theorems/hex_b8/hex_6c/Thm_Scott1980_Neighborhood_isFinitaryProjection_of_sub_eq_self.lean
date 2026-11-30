-- Prove2me | Theorems.hex_b8.hex_6c.Thm_Scott1980_Neighborhood_isFinitaryProjection_of_sub_eq_self
-- name    : Scott1980.Neighborhood.isFinitaryProjection_of_sub_eq_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:35:05.930189+00:00
-- url     : https://prove2.me/theorems/b86c100e-6faf-53a2-b1e0-40859025f74c
-- title:
--   Neighborhood: is Finitary Projection of sub eq self
-- statement:
--   **The easy half of Theorem 8.6's range characterization.** If `f` is a fixed point of `sub`,
--   then `f` is a finitary projection: `sub f = f` says exactly that `f` *is*
--   `retractionOfSubsystem (fixedNbhd_subsystem f)`, and Definition 8.3's corollary of Proposition 8.2
--   finishes immediately. (The converse — every finitary projection is a fixed point of `sub` — is
--   Theorem 8.5's harder direction; see the module docstring.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L151-L154
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L151-L154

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

theorem Scott1980.Neighborhood.isFinitaryProjection_of_sub_eq_self {f : ApproximableMap E E} (h : sub f = f) :
    IsFinitaryProjection f := by sorry

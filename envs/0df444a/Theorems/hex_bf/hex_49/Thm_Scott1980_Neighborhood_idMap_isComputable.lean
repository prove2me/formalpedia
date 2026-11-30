-- Prove2me | Theorems.hex_bf.hex_49.Thm_Scott1980_Neighborhood_idMap_isComputable
-- name    : Scott1980.Neighborhood.idMap_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:59:41.354662+00:00
-- url     : https://prove2.me/theorems/bf49b270-6d1b-5170-9fd4-5906bac1a6f3
-- title:
--   Neighborhood: id Map is Computable
-- statement:
--   **The identity map is computable** (the identity half of Proposition 7.3). The relation
--   `Xₙ I Xₘ` is `Xₙ ⊆ Xₘ` (`incl_computable`), which is recursively *decidable*, hence recursively
--   enumerable.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L78-L83
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean#L78-L83

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.idMap_isComputable (P : ComputablePresentation V) :
    IsComputableMap P P (idMap V) := by sorry

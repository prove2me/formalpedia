-- Prove2me | Theorems.hex_c3.hex_d8.Thm_Scott1980_Neighborhood_prod_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.prod_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:09:14.965157+00:00
-- url     : https://prove2.me/theorems/c3d8c730-9f40-544c-bfa6-5b9f5822c0c4
-- title:
--   Neighborhood: prod is Effectively Given
-- statement:
--   **Theorem 7.4 (Scott 1981, PRG-19).** The product of effectively given domains is effectively
--   given.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L139-L142
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem74.lean#L139-L142

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_e9.hex_26.Def_Scott1980_Neighborhood_Exercise319
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ α' β' : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.prod_isEffectivelyGiven (h₀ : V₀.IsEffectivelyGiven) (h₁ : V₁.IsEffectivelyGiven) :
    (prod V₀ V₁).IsEffectivelyGiven := by sorry

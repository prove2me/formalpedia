-- Prove2me | Theorems.hex_4a.hex_79.Thm_Scott1980_Neighborhood_Example78_PN_consistent
-- name    : Scott1980.Neighborhood.Example78.PN_consistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:33.715032+00:00
-- url     : https://prove2.me/theorems/4a79f825-165e-5161-ae4d-b3dd50a84759
-- title:
--   Example78: PN consistent
-- statement:
--   **Any two neighbourhoods of `PN` are consistent** (Scott: "any two neighbourhoods are
--   consistent"): their intersection `nbhd (n ||| m)` is itself a neighbourhood contained in both.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example78.lean#L94-L95
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example78.lean#L94-L95

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example78
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.Example78.PN_consistent (n m : ℕ) : ∃ k, nbhd k ⊆ nbhd n ∩ nbhd m := by sorry

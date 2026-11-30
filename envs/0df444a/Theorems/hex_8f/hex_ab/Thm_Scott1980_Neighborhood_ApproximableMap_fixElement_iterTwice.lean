-- Prove2me | Theorems.hex_8f.hex_ab.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_iterTwice
-- name    : Scott1980.Neighborhood.ApproximableMap.fixElement_iterTwice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:32:13.948213+00:00
-- url     : https://prove2.me/theorems/8fab8989-65fc-53fa-8286-e05c5c41c382
-- title:
--   Approximable Map: fix Element iter Twice
-- statement:
--   **Exercise 5.9 (Scott 1981, PRG-19).** In particular `fix(f) = fix(f²)`: the `f²`-chain
--   `f^{2n}(⊥)` is cofinal in the `f`-chain `fⁿ(⊥)`, so the two least fixed points coincide.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L162-L174
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise509.lean#L162-L174

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_72.hex_5a.Def_Scott1980_Neighborhood_Exercise509
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.fixElement_iterTwice (f : ApproximableMap V V) :
    f.fixElement = (f.comp f).fixElement := by sorry

-- Prove2me | Theorems.hex_62.hex_23.Thm_Scott1980_Neighborhood_Example62A_A_domain_equation
-- name    : Scott1980.Neighborhood.Example62A.A_domain_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:02:15.688825+00:00
-- url     : https://prove2.me/theorems/6223d71d-0d9a-54d6-8d14-59f546e88261
-- title:
--   Example62 A: A domain equation
-- statement:
--   **Example 6.2 (Scott 1981, PRG-19) — the domain equation `A ≅ Aⁿ + Aⁿ`.** Scott's "simple, yet
--   interesting generalization of `B`": the domain `A` over `{0,1}*` (whose non-`⊥` elements are the two
--   copies — left `−` and right `+` — of an `n`-tuple of elements of `A`) is isomorphic to the separated
--   sum `Aⁿ + Aⁿ` of two copies of its own `n`-fold cartesian power.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62A.lean#L556-L556
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62A.lean#L556-L556

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_5e.hex_d1.Def_Scott1980_Neighborhood_Example62A
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62A
open NeighborhoodSystem ApproximableMap ExampleB
variable {β : Type*} {n : ℕ}
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62A.A_domain_equation (hn : 0 < n) : Asys n hn ≅ᴰ AAsys hn := by sorry

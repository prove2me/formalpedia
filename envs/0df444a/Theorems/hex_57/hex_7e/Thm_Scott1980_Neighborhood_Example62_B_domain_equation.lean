-- Prove2me | Theorems.hex_57.hex_7e.Thm_Scott1980_Neighborhood_Example62_B_domain_equation
-- name    : Scott1980.Neighborhood.Example62.B_domain_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:01:38.943345+00:00
-- url     : https://prove2.me/theorems/577e68f0-d0c1-5dcc-98fa-3b7a8cdb10dc
-- title:
--   Example62: B domain equation
-- statement:
--   **Example 6.2 (Scott 1981, PRG-19) — the domain equation `B ≅ B + B`.** Scott's binary-sequence
--   domain `B` is, as a domain, isomorphic to `B + B`: a sequence is bottom, or begins with `0`, or begins
--   with `1`, the two non-bottom cases giving the two summands.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62.lean#L379-L380
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62.lean#L379-L380

import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ExampleB
open Scott1980.Neighborhood.Example62

theorem Scott1980.Neighborhood.Example62.B_domain_equation : B ≅ᴰ sum B B B_nonempty B_nonempty := by sorry

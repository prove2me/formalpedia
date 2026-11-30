-- Prove2me | Theorems.hex_b0.hex_a4.Thm_Scott1980_Neighborhood_le_idMap_piD
-- name    : Scott1980.Neighborhood.le_idMap_piD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:57.793406+00:00
-- url     : https://prove2.me/theorems/b0a4bec3-a07b-45de-9c9a-b0558a90f33a
-- title:
--   Neighborhood: le id Map pi D
-- statement:
--   **`Π(d) ≤ I`, for any `d`.** Chains: `subU(t) ⊑ t` (`subU`'s own projection property) with
--   `f`'s monotonicity to get `f(subU(t)) ⊑ f(t)`, then the "type at `t`"'s own `≤ I` (from
--   `isFinitaryProjection_decode_subU`) to get `(type at t)(f(subU(t))) ⊑ f(subU(t))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L338-L353
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L338-L353

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.le_idMap_piD (d : ApproximableMap U U) : piD d ≤ idMap (funSpace U U) := by sorry

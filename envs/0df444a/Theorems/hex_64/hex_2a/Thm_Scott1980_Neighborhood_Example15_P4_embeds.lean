-- Prove2me | Theorems.hex_64.hex_2a.Thm_Scott1980_Neighborhood_Example15_P4_embeds
-- name    : Scott1980.Neighborhood.Example15.P4_embeds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:27:39.561063+00:00
-- url     : https://prove2.me/theorems/642a7ae1-d358-58c5-97f6-4c45e7ba8e76
-- title:
--   Example15: P4 embeds
-- statement:
--   **New corollary for Example 1.5.** The finite powerset system is countable, so the first
--   sentence of Theorem 8.8 applies. Scott does not separately state this embedding.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/PalomarExamples.lean#L22-L23
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/PalomarExamples.lean#L22-L23

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_dd.hex_c2.Def_Scott1980_Neighborhood_PalomarExamples
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example15

theorem Scott1980.Neighborhood.Example15.P4_embeds : neighborhoodSystem ⊴ U := by sorry

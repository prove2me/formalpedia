-- Prove2me | Theorems.hex_d4.hex_b3.Thm_Scott1980_Neighborhood_levelSet_compl
-- name    : Scott1980.Neighborhood.levelSet_compl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:35:05.64186+00:00
-- url     : https://prove2.me/theorems/d4b346b7-098b-5dae-a269-0931342acf30
-- title:
--   Neighborhood: level Set compl
-- statement:
--   **`levelSet` is closed under complement** (within the "`∅`-or-genuine" dichotomy every closure
--   fact in this development uses): the bitmask that selects exactly the residues `< 2^k` *not*
--   selected by `m`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L107-L113
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L107-L113

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.levelSet_compl (k m : ℕ) :
    (levelSet k m)ᶜ = levelSet k (bitmaskOf ((Finset.range (2 ^ k)).filter
      (fun ℓ => ¬ m.testBit ℓ))) := by sorry

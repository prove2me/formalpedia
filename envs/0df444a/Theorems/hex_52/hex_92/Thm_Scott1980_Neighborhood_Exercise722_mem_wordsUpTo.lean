-- Prove2me | Theorems.hex_52.hex_92.Thm_Scott1980_Neighborhood_Exercise722_mem_wordsUpTo
-- name    : Scott1980.Neighborhood.Exercise722.mem_wordsUpTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:51:29.127981+00:00
-- url     : https://prove2.me/theorems/529281e2-b9de-48e5-adc7-b3b9bdb80368
-- title:
--   Exercise722: mem words Up To
-- statement:
--   The Exercise722 construction uses the mem words Up To property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Words.lean#L28-L62
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Words.lean#L28-L62

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_ab.hex_c8.Def_Scott1980_Neighborhood_Exercise722Words
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.mem_wordsUpTo (n : ℕ) {w : List Bool} : w ∈ wordsUpTo n ↔ w.length ≤ n := by sorry

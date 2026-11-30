-- Prove2me | Theorems.hex_68.hex_3b.Thm_Scott1980_Neighborhood_myFirstBit_spec
-- name    : Scott1980.Neighborhood.myFirstBit_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:17.267189+00:00
-- url     : https://prove2.me/theorems/683bdbab-3a79-4769-a63d-a4b9fe9fbbaf
-- title:
--   Neighborhood: my First Bit spec
-- statement:
--   **The core invariant, by induction on `N`.** Either `myFirstBit m N` is a genuine witness
--   below `N` (`< N`, `testBit` true there, and no smaller index witnesses), or nothing witnesses
--   below `N` at all and `myFirstBit m N` sits exactly at the sentinel `N`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L80-L114
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L80-L114

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.myFirstBit_spec (m N : ℕ) :
    (myFirstBit m N < N ∧ m.testBit (myFirstBit m N) = true ∧
        ∀ j < myFirstBit m N, m.testBit j = false) ∨
      (myFirstBit m N = N ∧ ∀ j < N, m.testBit j = false) := by sorry

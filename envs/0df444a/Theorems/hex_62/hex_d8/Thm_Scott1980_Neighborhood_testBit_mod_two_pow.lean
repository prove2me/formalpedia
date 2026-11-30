-- Prove2me | Theorems.hex_62.hex_d8.Thm_Scott1980_Neighborhood_testBit_mod_two_pow
-- name    : Scott1980.Neighborhood.testBit_mod_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:33:07.775322+00:00
-- url     : https://prove2.me/theorems/62d89eb2-aa4d-5aa2-a3f4-751d2a7c33a4
-- title:
--   Neighborhood: test Bit mod two pow
-- statement:
--   **`n % 2^k`'s bit `i`** is `n`'s own bit `i` when `i < k` (the low bits are preserved by
--   reduction mod `2^k`), and `false` otherwise (nothing above bit `k-1` survives). Proved via the
--   division algorithm (`Nat.div_add_mod`) fed into `Nat.testBit_two_pow_mul_add`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L49-L58
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L49-L58

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.testBit_mod_two_pow (n k i : ℕ) :
    (n % 2 ^ k).testBit i = (decide (i < k) && n.testBit i) := by sorry

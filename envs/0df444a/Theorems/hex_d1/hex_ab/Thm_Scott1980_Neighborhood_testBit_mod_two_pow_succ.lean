-- Prove2me | Theorems.hex_d1.hex_ab.Thm_Scott1980_Neighborhood_testBit_mod_two_pow_succ
-- name    : Scott1980.Neighborhood.testBit_mod_two_pow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:34:46.394915+00:00
-- url     : https://prove2.me/theorems/d1ab92e7-a318-5cd9-bdc2-c5c7963b194a
-- title:
--   Neighborhood: test Bit mod two pow succ
-- statement:
--   Specialization of `testBit_mod_two_pow` used repeatedly below: reducing mod `2^(i+1)` never
--   disturbs bit `i` itself.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L62-L64
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813a.lean#L62-L64

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.testBit_mod_two_pow_succ (n i : ℕ) :
    (n % 2 ^ (i + 1)).testBit i = n.testBit i := by sorry

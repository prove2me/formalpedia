-- Prove2me | Theorems.hex_b5.hex_a2.Thm_Domain_Recursive_pair_le_pair
-- name    : Domain.Recursive.pair_le_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:32:08.114277+00:00
-- url     : https://prove2.me/theorems/b5a2a67c-66c9-53e6-ba1f-1729518c7a28
-- title:
--   Recursive: pair le pair
-- statement:
--   `Nat.pair` is weakly monotone in both arguments jointly.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L733-L735
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L733-L735

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive

theorem Domain.Recursive.pair_le_pair {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    Nat.pair a b ≤ Nat.pair a' b' := by sorry

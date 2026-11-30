-- Prove2me | Theorems.hex_7e.hex_8c.Thm_Domain_Recursive_bExistsFn_congr
-- name    : Domain.Recursive.bExistsFn_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:33:25.020799+00:00
-- url     : https://prove2.me/theorems/7e8c1f7b-27d9-5c14-8208-114f8e54e3aa
-- title:
--   Recursive: b Exists Fn congr
-- statement:
--   `bExistsFn` only depends on `g` through its values on the search range `{pair i n | i < N}`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1030-L1037
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1030-L1037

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

theorem Domain.Recursive.bExistsFn_congr {g1 g2 : ℕ → ℕ} {n N : ℕ}
    (h : ∀ i < N, g1 (Nat.pair i n) = g2 (Nat.pair i n)) : bExistsFn g1 n N = bExistsFn g2 n N := by sorry

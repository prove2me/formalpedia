-- Prove2me | Theorems.hex_53.hex_a9.Thm_Domain_Recursive_list_eq_of_getD
-- name    : Domain.Recursive.list_eq_of_getD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:02:01.284219+00:00
-- url     : https://prove2.me/theorems/53a9f543-e78d-5e0f-94f0-715064ceab4e
-- title:
--   Recursive: list eq of get D
-- statement:
--   Two lists agree when every `getD` index does. (Choice-free: `by_contra`/`Classical.choice` is
--   avoided by case-splitting on `Nat.lt_trichotomy` — a decidable fact — instead.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2678-L2693
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2678-L2693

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

theorem Domain.Recursive.list_eq_of_getD {l1 l2 : List ℕ} (h : ∀ i d, l1.getD i d = l2.getD i d) : l1 = l2 := by sorry

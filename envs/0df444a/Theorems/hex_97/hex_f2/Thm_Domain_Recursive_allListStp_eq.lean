-- Prove2me | Theorems.hex_97.hex_f2.Thm_Domain_Recursive_allListStp_eq
-- name    : Domain.Recursive.allListStp_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:06:09.88202+00:00
-- url     : https://prove2.me/theorems/97f26f49-24bd-4df8-a89f-d6f64a91b766
-- title:
--   Recursive: all List Stp eq
-- statement:
--   The Recursive construction uses the all List Stp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1594-L1596
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1594-L1596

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

theorem Domain.Recursive.allListStp_eq (g : ℕ → ℕ) (acc x p : ℕ) :
    allListStp g (Nat.pair x (Nat.pair acc p)) = selectFn acc (isOne (g (Nat.pair x p))) 0 := by sorry

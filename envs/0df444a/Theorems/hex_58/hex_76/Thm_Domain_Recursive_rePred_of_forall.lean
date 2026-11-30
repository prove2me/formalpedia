-- Prove2me | Theorems.hex_58.hex_76.Thm_Domain_Recursive_rePred_of_forall
-- name    : Domain.Recursive.rePred_of_forall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:14.022082+00:00
-- url     : https://prove2.me/theorems/58766506-345e-577b-82c5-0a475578daf4
-- title:
--   Recursive: re Pred of forall
-- statement:
--   An always-true predicate is recursively enumerable.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L508-L509
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L508-L509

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

theorem Domain.Recursive.rePred_of_forall {p : ℕ → Prop} (h : ∀ n, p n) : REPred p := by sorry

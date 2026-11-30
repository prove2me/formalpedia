-- Prove2me | Theorems.hex_89.hex_81.Thm_Domain_Recursive_recDecidable_of_forall
-- name    : Domain.Recursive.recDecidable_of_forall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:13.813362+00:00
-- url     : https://prove2.me/theorems/89816cdd-56e0-5e61-a118-8270010952c1
-- title:
--   Recursive: rec Decidable of forall
-- statement:
--   An always-true predicate is recursively decidable (constant decider `1`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L383-L384
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L383-L384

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

theorem Domain.Recursive.recDecidable_of_forall {p : ℕ → Prop} (h : ∀ n, p n) : RecDecidable p := by sorry

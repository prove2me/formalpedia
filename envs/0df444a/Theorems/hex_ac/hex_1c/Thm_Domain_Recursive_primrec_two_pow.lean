-- Prove2me | Theorems.hex_ac.hex_1c.Thm_Domain_Recursive_primrec_two_pow
-- name    : Domain.Recursive.primrec_two_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:58.858131+00:00
-- url     : https://prove2.me/theorems/ac1c20e1-f40a-599b-bdb7-5814929ec434
-- title:
--   Recursive: primrec two pow
-- statement:
--   `n ↦ 2 ^ g n` is primitive recursive when `g` is.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L853-L855
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L853-L855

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

theorem Domain.Recursive.primrec_two_pow {g : ℕ → ℕ} (hg : Nat.Primrec g) : Nat.Primrec (fun n => 2 ^ g n) := by sorry

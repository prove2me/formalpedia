-- Prove2me | Theorems.hex_5c.hex_6c.Thm_Domain_Recursive_primrec_mul
-- name    : Domain.Recursive.primrec_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:12.654981+00:00
-- url     : https://prove2.me/theorems/5c6cc781-aa11-5b69-bc82-5d5f04ee527c
-- title:
--   Recursive: primrec mul
-- statement:
--   Multiplication is primitive recursive (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L251-L256
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L251-L256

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

theorem Domain.Recursive.primrec_mul : Nat.Primrec (Nat.unpaired (· * ·)) := by sorry

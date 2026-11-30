-- Prove2me | Theorems.hex_60.hex_f5.Thm_Domain_Recursive_primrec_pow
-- name    : Domain.Recursive.primrec_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:38.382507+00:00
-- url     : https://prove2.me/theorems/60f512c8-0fae-5389-899f-441cfbe42602
-- title:
--   Recursive: primrec pow
-- statement:
--   **Exponentiation is primitive recursive** (`unpaired (b, e) ↦ b ^ e`), choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L839-L844
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L839-L844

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

theorem Domain.Recursive.primrec_pow : Nat.Primrec (Nat.unpaired fun b e => b ^ e) := by sorry

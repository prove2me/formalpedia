-- Prove2me | Theorems.hex_bd.hex_19.Thm_Domain_Recursive_primrec_add
-- name    : Domain.Recursive.primrec_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:56:41.865968+00:00
-- url     : https://prove2.me/theorems/bd19c306-5164-5c52-a5a6-2846f564d7ed
-- title:
--   Recursive: primrec add
-- statement:
--   Addition is primitive recursive (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L244-L248
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L244-L248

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

theorem Domain.Recursive.primrec_add : Nat.Primrec (Nat.unpaired (· + ·)) := by sorry

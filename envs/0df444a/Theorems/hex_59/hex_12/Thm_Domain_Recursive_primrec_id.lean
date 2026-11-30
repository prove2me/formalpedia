-- Prove2me | Theorems.hex_59.hex_12.Thm_Domain_Recursive_primrec_id
-- name    : Domain.Recursive.primrec_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:51:45.094132+00:00
-- url     : https://prove2.me/theorems/591249fd-bd90-4929-9592-0db44f3f2dc2
-- title:
--   Recursive: primrec id
-- statement:
--   `id` is primitive recursive (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L226-L227
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L226-L227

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

theorem Domain.Recursive.primrec_id : Nat.Primrec id := by sorry

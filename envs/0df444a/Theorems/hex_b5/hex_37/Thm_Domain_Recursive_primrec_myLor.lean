-- Prove2me | Theorems.hex_b5.hex_37.Thm_Domain_Recursive_primrec_myLor
-- name    : Domain.Recursive.primrec_myLor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:58:13.594192+00:00
-- url     : https://prove2.me/theorems/b5376bd5-10b7-554c-a969-b6af61e43a22
-- title:
--   Recursive: primrec my Lor
-- statement:
--   **Bitwise OR is primitive recursive** (the `Nat.unpaired` form), choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1838-L1852
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1838-L1852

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

theorem Domain.Recursive.primrec_myLor : Nat.Primrec (fun t => myLor t.unpair.1 t.unpair.2) := by sorry

-- Prove2me | Theorems.hex_86.hex_c6.Thm_Domain_Recursive_primrec_decodeFuelOkChar2
-- name    : Domain.Recursive.primrec_decodeFuelOkChar2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:03:14.674523+00:00
-- url     : https://prove2.me/theorems/86c62ffc-e6f7-54bd-87d2-2b043c6040b8
-- title:
--   Recursive: primrec decode Fuel Ok Char2
-- statement:
--   **`decodeFuelOkChar` is jointly primitive recursive in `(fuel, code)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2396-L2407
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2396-L2407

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

theorem Domain.Recursive.primrec_decodeFuelOkChar2 : Nat.Primrec (fun s => decodeFuelOkChar s.unpair.1 s.unpair.2) := by sorry

-- Prove2me | Theorems.hex_55.hex_15.Thm_Domain_Recursive_myLor_eq_lor
-- name    : Domain.Recursive.myLor_eq_lor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:59:12.198043+00:00
-- url     : https://prove2.me/theorems/551526a9-9dfb-450f-a4de-846383b0caf9
-- title:
--   Recursive: my Lor eq lor
-- statement:
--   **Correctness of the iterative bitwise OR.** `myLor a b = a ||| b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1557-L1567
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1557-L1567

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

theorem Domain.Recursive.myLor_eq_lor (a b : ℕ) : myLor a b = a ||| b := by sorry

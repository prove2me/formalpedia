-- Prove2me | Theorems.hex_b8.hex_67.Thm_Domain_Recursive_primrec_consistentBChar2
-- name    : Domain.Recursive.primrec_consistentBChar2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:23.920172+00:00
-- url     : https://prove2.me/theorems/b8675edf-76d3-5720-82f4-8c5fe8224ea4
-- title:
--   Recursive: primrec consistent BChar2
-- statement:
--   **`consistentBChar` is jointly primitive recursive in `(fuel, c1, c2)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3813-L3822
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3813-L3822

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
open Scott1980.Neighborhood Exercise722

theorem Domain.Recursive.primrec_consistentBChar2 :
    Nat.Primrec (fun s => consistentBChar s.unpair.1 s.unpair.2.unpair.1 s.unpair.2.unpair.2) := by sorry

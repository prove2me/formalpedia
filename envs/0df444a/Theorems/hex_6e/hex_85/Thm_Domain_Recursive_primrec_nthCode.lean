-- Prove2me | Theorems.hex_6e.hex_85.Thm_Domain_Recursive_primrec_nthCode
-- name    : Domain.Recursive.primrec_nthCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:39.759217+00:00
-- url     : https://prove2.me/theorems/6e85c83f-70b3-52a9-a0a6-1b64480a7567
-- title:
--   Recursive: primrec nth Code
-- statement:
--   `nthCode` is primitive recursive in `(c, i, d)` (coded as `pair c (pair i d)`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1922-L1926
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1922-L1926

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

theorem Domain.Recursive.primrec_nthCode : Nat.Primrec
    (fun t => nthCode t.unpair.1 t.unpair.2.unpair.1 t.unpair.2.unpair.2) := by sorry

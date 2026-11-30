-- Prove2me | Theorems.hex_69.hex_a9.Thm_Domain_Recursive_primrec_fuelTable
-- name    : Domain.Recursive.primrec_fuelTable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:58:25.213927+00:00
-- url     : https://prove2.me/theorems/69a98e5a-81e1-5c96-bdcd-26bce1289a41
-- title:
--   Recursive: primrec fuel Table
-- statement:
--   `fuelTable bodyLookup · ·` is primitive recursive in `(bound, fuel)` (coded `pair bound
--   fuel`), whenever `bodyLookup` is. Mirrors `primrec_tabCode`'s `Nat.Primrec.prec` packaging.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2123-L2150
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2123-L2150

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
set_option maxHeartbeats 1000000

theorem Domain.Recursive.primrec_fuelTable {bodyLookup : ℕ → ℕ} (hbodyLookup : Nat.Primrec bodyLookup) :
    Nat.Primrec (fun t => fuelTable bodyLookup t.unpair.1 t.unpair.2) := by sorry

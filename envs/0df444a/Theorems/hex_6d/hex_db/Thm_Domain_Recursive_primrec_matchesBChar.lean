-- Prove2me | Theorems.hex_6d.hex_db.Thm_Domain_Recursive_primrec_matchesBChar
-- name    : Domain.Recursive.primrec_matchesBChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:07:05.648381+00:00
-- url     : https://prove2.me/theorems/6ddbc0f9-5d61-5650-b03e-b0677beb86ae
-- title:
--   Recursive: primrec matches BChar
-- statement:
--   The Recursive construction uses the primrec matches BChar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3409-L3413
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3409-L3413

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

theorem Domain.Recursive.primrec_matchesBChar : ∀ fuel, Nat.Primrec (fun t => matchesBChar fuel t.unpair.1 t.unpair.2)
  := by sorry

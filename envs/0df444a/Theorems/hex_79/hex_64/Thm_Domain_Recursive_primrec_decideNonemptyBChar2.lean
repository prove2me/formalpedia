-- Prove2me | Theorems.hex_79.hex_64.Thm_Domain_Recursive_primrec_decideNonemptyBChar2
-- name    : Domain.Recursive.primrec_decideNonemptyBChar2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:25.895132+00:00
-- url     : https://prove2.me/theorems/796487ef-08e6-5bb8-b099-ec62ee9a20a2
-- title:
--   Recursive: primrec decide Nonempty BChar2
-- statement:
--   The Recursive construction uses the primrec decide Nonempty BChar2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3794-L3810
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3794-L3810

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

theorem Domain.Recursive.primrec_decideNonemptyBChar2 :
    Nat.Primrec (fun s => decideNonemptyBChar s.unpair.1 s.unpair.2) := by sorry

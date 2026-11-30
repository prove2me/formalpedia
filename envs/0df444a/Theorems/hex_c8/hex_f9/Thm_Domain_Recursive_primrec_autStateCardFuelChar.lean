-- Prove2me | Theorems.hex_c8.hex_f9.Thm_Domain_Recursive_primrec_autStateCardFuelChar
-- name    : Domain.Recursive.primrec_autStateCardFuelChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:20.792201+00:00
-- url     : https://prove2.me/theorems/c8f9a4b6-6c6f-52a0-a0f6-c844863a7ae3
-- title:
--   Recursive: primrec aut State Card Fuel Char
-- statement:
--   The Recursive construction uses the primrec aut State Card Fuel Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3112-L3116
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3112-L3116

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

theorem Domain.Recursive.primrec_autStateCardFuelChar : ∀ fuel, Nat.Primrec (fun c => autStateCardFuelChar fuel c)
  := by sorry

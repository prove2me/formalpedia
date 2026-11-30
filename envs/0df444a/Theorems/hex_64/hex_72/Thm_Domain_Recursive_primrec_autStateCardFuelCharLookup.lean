-- Prove2me | Theorems.hex_64.hex_72.Thm_Domain_Recursive_primrec_autStateCardFuelCharLookup
-- name    : Domain.Recursive.primrec_autStateCardFuelCharLookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:06:26.931976+00:00
-- url     : https://prove2.me/theorems/64727873-2f93-5934-b53a-317b2f5ee746
-- title:
--   Recursive: primrec aut State Card Fuel Char Lookup
-- statement:
--   The Recursive construction uses the primrec aut State Card Fuel Char Lookup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3134-L3194
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3134-L3194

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

theorem Domain.Recursive.primrec_autStateCardFuelCharLookup : Nat.Primrec autStateCardFuelCharLookup := by sorry

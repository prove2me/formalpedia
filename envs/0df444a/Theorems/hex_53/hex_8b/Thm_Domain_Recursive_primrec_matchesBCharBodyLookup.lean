-- Prove2me | Theorems.hex_53.hex_8b.Thm_Domain_Recursive_primrec_matchesBCharBodyLookup
-- name    : Domain.Recursive.primrec_matchesBCharBodyLookup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:08:55.788135+00:00
-- url     : https://prove2.me/theorems/538bf2b1-3ab6-4d53-a9e0-c0d79c39e7c6
-- title:
--   Recursive: primrec matches BChar Body Lookup
-- statement:
--   The Recursive construction uses the primrec matches BChar Body Lookup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3501-L3580
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3501-L3580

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
set_option maxHeartbeats 4000000

theorem Domain.Recursive.primrec_matchesBCharBodyLookup : Nat.Primrec matchesBCharBodyLookup := by sorry

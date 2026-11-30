-- Prove2me | Theorems.hex_8d.hex_41.Thm_Domain_Recursive_primrec_listEqStp
-- name    : Domain.Recursive.primrec_listEqStp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:04:59.625141+00:00
-- url     : https://prove2.me/theorems/8d4148df-af1f-48a2-9c1d-19f34ef118ef
-- title:
--   Recursive: primrec list Eq Stp
-- statement:
--   The Recursive construction uses the primrec list Eq Stp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2620-L2624
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2620-L2624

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
set_option maxHeartbeats 800000

theorem Domain.Recursive.primrec_listEqStp : Nat.Primrec listEqStp := by sorry

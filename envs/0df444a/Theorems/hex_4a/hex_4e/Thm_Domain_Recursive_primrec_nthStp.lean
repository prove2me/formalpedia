-- Prove2me | Theorems.hex_4a.hex_4e.Thm_Domain_Recursive_primrec_nthStp
-- name    : Domain.Recursive.primrec_nthStp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:59:15.716506+00:00
-- url     : https://prove2.me/theorems/4a4ea208-7606-5775-b781-168ab01c3923
-- title:
--   Recursive: primrec nth Stp
-- statement:
--   The Recursive construction uses the primrec nth Stp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1907-L1919
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1907-L1919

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

theorem Domain.Recursive.primrec_nthStp : Nat.Primrec nthStp := by sorry

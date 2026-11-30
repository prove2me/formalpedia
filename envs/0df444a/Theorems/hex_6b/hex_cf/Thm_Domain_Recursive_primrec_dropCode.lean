-- Prove2me | Theorems.hex_6b.hex_cf.Thm_Domain_Recursive_primrec_dropCode
-- name    : Domain.Recursive.primrec_dropCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:05:48.894638+00:00
-- url     : https://prove2.me/theorems/6bcfd32f-7e12-5a10-9eed-2c24cbc2998b
-- title:
--   Recursive: primrec drop Code
-- statement:
--   The Recursive construction uses the primrec drop Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2921-L2929
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2921-L2929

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

theorem Domain.Recursive.primrec_dropCode : Nat.Primrec (fun t => dropCode t.unpair.1 t.unpair.2) := by sorry

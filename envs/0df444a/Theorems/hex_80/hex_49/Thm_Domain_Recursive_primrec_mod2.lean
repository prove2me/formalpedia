-- Prove2me | Theorems.hex_80.hex_49.Thm_Domain_Recursive_primrec_mod2
-- name    : Domain.Recursive.primrec_mod2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:05.861574+00:00
-- url     : https://prove2.me/theorems/8049572b-c28b-5b34-81cd-873392eebf34
-- title:
--   Recursive: primrec mod2
-- statement:
--   The Recursive construction uses the primrec mod2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L894-L896
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L894-L896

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

theorem Domain.Recursive.primrec_mod2 : Nat.Primrec (fun n => n % 2) := by sorry

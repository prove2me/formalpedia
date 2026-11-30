-- Prove2me | Theorems.hex_ad.hex_03.Thm_Domain_Recursive_primrec_div2
-- name    : Domain.Recursive.primrec_div2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:52:57.706552+00:00
-- url     : https://prove2.me/theorems/ad03ee0a-ae6e-59d3-aa4f-7da2eecff7dd
-- title:
--   Recursive: primrec div2
-- statement:
--   The Recursive construction uses the primrec div2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L890-L892
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L890-L892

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

theorem Domain.Recursive.primrec_div2 : Nat.Primrec (fun n => n / 2) := by sorry

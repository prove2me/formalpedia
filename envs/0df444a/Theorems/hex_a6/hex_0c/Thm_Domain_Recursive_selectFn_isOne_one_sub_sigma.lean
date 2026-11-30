-- Prove2me | Theorems.hex_a6.hex_0c.Thm_Domain_Recursive_selectFn_isOne_one_sub_sigma
-- name    : Domain.Recursive.selectFn_isOne_one_sub_sigma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:01:48.950465+00:00
-- url     : https://prove2.me/theorems/a60c6b1e-6014-5324-b2f6-de2d9e0d26ed
-- title:
--   Recursive: select Fn is One one sub sigma
-- statement:
--   The Recursive construction uses the select Fn is One one sub sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2246-L2256
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2246-L2256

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

theorem Domain.Recursive.selectFn_isOne_one_sub_sigma (u : ℕ) :
    selectFn (isOne (1 - u)) 1 0 = 1 ↔ u = 0 := by sorry

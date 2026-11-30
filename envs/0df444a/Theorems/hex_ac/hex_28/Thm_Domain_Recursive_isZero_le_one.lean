-- Prove2me | Theorems.hex_ac.hex_28.Thm_Domain_Recursive_isZero_le_one
-- name    : Domain.Recursive.isZero_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:53:02.844668+00:00
-- url     : https://prove2.me/theorems/ac28c256-0a08-598a-b03c-1120c2f10de9
-- title:
--   Recursive: is Zero le one
-- statement:
--   The Recursive construction uses the is Zero le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L932-L932
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L932-L932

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

theorem Domain.Recursive.isZero_le_one (n : ℕ) : isZero n ≤ 1 := by sorry

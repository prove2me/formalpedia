-- Prove2me | Theorems.hex_d5.hex_09.Thm_Domain_Recursive_takeCode_le
-- name    : Domain.Recursive.takeCode_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:44.82986+00:00
-- url     : https://prove2.me/theorems/d5098b19-1218-561a-8e0c-2e4984878893
-- title:
--   Recursive: take Code le
-- statement:
--   The Recursive construction uses the take Code le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2848-L2852
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L2848-L2852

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

theorem Domain.Recursive.takeCode_le (n c : ℕ) : takeCode n c ≤ c := by sorry

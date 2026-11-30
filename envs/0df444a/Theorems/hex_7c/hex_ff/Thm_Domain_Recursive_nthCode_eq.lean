-- Prove2me | Theorems.hex_7c.hex_ff.Thm_Domain_Recursive_nthCode_eq
-- name    : Domain.Recursive.nthCode_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:54:22.817463+00:00
-- url     : https://prove2.me/theorems/7cffb750-1e61-5ecb-b379-552a835a0c4e
-- title:
--   Recursive: nth Code eq
-- statement:
--   The Recursive construction uses the nth Code eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1900-L1905
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L1900-L1905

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

theorem Domain.Recursive.nthCode_eq (c i d : ℕ) : nthCode c i d = (decodeList c).getD i d := by sorry

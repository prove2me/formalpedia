-- Prove2me | Theorems.hex_88.hex_0c.Thm_Domain_Recursive_codeBound_ge
-- name    : Domain.Recursive.codeBound_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:07:10.581822+00:00
-- url     : https://prove2.me/theorems/880c2a76-d7d4-5cd9-aa90-1c4dcfd3802d
-- title:
--   Recursive: code Bound ge
-- statement:
--   The Recursive construction uses the code Bound ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3630-L3656
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Recursive.lean#L3630-L3656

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

theorem Domain.Recursive.codeBound_ge (n c : ℕ) (hlen : (decodeList c).length ≤ n)
    (hbin : ∀ x ∈ decodeList c, x ≤ 1) : c < codeBound n := by sorry

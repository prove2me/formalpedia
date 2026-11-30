-- Prove2me | Theorems.hex_62.hex_d4.Thm_Scott1980_Neighborhood_fixPStep_foldl_snd
-- name    : Scott1980.Neighborhood.fixPStep_foldl_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:14:13.922132+00:00
-- url     : https://prove2.me/theorems/62d415a5-a165-400a-ac8d-a51c0ceedfa5
-- title:
--   Neighborhood: fix PStep foldl snd
-- statement:
--   The `foldCode` flag is `1` iff the start flag is `1` and the whole chain is consistent.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L282-L315
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem76.lean#L282-L315

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
variable (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.fixPStep_foldl_snd (fincl : ℕ → ℕ) (c : ℕ) :
    ∀ (full : List ℕ) (prev fl : ℕ), fl ≤ 1 →
      ((List.foldl (fixPStep fincl c) (Nat.pair prev fl) full).unpair.2 = 1 ↔
        fl = 1 ∧ chainDec fincl c prev full) := by sorry

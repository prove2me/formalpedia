-- Prove2me | Theorems.hex_a0.hex_bc.Thm_Scott1980_Neighborhood_Exercise722_exists_diff_word_short
-- name    : Scott1980.Neighborhood.Exercise722.exists_diff_word_short
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:10.178336+00:00
-- url     : https://prove2.me/theorems/a0bcfd65-24dc-5935-8df3-2b2b381ec7cd
-- title:
--   Exercise722: exists diff word short
-- statement:
--   **The shortest witness of `denote e₁ ⊄ denote e₂`, if any, is short.** Generic
--   `exists_accepted_word_short` applied to `diffNFA`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L316-L324
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Equiv.lean#L316-L324

import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set

theorem Scott1980.Neighborhood.Exercise722.exists_diff_word_short {e1 e2 : SExpr} (h : ¬ denote e1 ⊆ denote e2) :
    ∃ w, w.length < Fintype.card (Finset (autState e1) × Finset (autState e2)) ∧
      w ∈ denote e1 ∧ w ∉ denote e2 := by sorry

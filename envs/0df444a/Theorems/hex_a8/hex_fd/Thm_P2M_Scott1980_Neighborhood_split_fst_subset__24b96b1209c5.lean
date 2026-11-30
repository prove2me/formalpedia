-- Prove2me | Theorems.hex_a8.hex_fd.Thm_P2M_Scott1980_Neighborhood_split_fst_subset__24b96b1209c5
-- name    : P2M_Scott1980_Neighborhood_split_fst_subset__24b96b1209c5
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:09:18.934137+00:00
-- url     : https://prove2.me/theorems/a8fde0f4-4c71-5127-a6c9-54749475a29e
-- title:
--   P2 M Scott1980 Neighborhood split fst subset  24b96b1209c5: P2 M Scott1980 Neighborhood split fst subset  24b96b1209c5
-- statement:
--   **Generalization of `Theorem88.lean`'s `split_fst_subset`**: a splitting operation's first
--   output is a subset of `B` (from `I ∪ J = B`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L296-L300
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L296-L300

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem P2M_Scott1980_Neighborhood_split_fst_subset__24b96b1209c5 {α γ : Type*} {E : NeighborhoodSystem γ}
    {split : Set α → Set γ → Set α → Set γ × Set γ} (hsplit : SplitSpec' E split)
    {A : Set α} {B : Set γ} (hAB : A = ∅ ↔ B = ∅) (hBE : B = ∅ ∨ E.mem B) (Xn : Set α) :
    (split A B Xn).1 ⊆ B := by sorry

alias «Scott1980».«Neighborhood».«split_fst_subset'» := P2M_Scott1980_Neighborhood_split_fst_subset__24b96b1209c5

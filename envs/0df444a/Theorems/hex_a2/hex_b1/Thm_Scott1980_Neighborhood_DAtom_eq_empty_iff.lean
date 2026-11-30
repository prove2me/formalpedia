-- Prove2me | Theorems.hex_a2.hex_b1.Thm_Scott1980_Neighborhood_DAtom_eq_empty_iff
-- name    : Scott1980.Neighborhood.DAtom_eq_empty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:01.824575+00:00
-- url     : https://prove2.me/theorems/a2b1fa17-0156-4bf5-a35f-4767369d0898
-- title:
--   Neighborhood: DAtom eq empty iff
-- statement:
--   **The core emptiness characterization.** `DAtom pos neg` is empty iff either the positive
--   part is inconsistent, or the meet's own index `idx` already lies inside some negative target
--   `Xⱼ` (forcing every candidate below it there too).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L219-L255
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L219-L255

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)

theorem Scott1980.Neighborhood.DAtom_eq_empty_iff
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (pos neg : List ℕ) :
    DAtom P pos neg = ∅ ↔
      (meetFold P cons pos).unpair.1 ≠ 1 ∨
        ∃ j ∈ neg, P.X (meetFold P cons pos).unpair.2 ⊆ P.X j := by sorry

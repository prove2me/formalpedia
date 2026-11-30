-- Prove2me | Theorems.hex_8b.hex_f9.Thm_Scott1980_Neighborhood_transfer_empty_iff
-- name    : Scott1980.Neighborhood.transfer_empty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:34.399643+00:00
-- url     : https://prove2.me/theorems/8bf973a9-df63-5943-a617-a1bb7995e322
-- title:
--   Neighborhood: transfer empty iff
-- statement:
--   **The transfer lemma.** A finite Boolean combination of the `X i` (`i` ranging over the
--   finite constraint list `cs`, `true` meaning "in", `false` meaning "out") is non-empty in `D`'s
--   carrier `Δ` iff the *same* Boolean combination of the `Y i := Yseq X Δ i` is non-empty in `U`'s
--   master neighborhood. This is the single fact from which the order-isomorphism `D ≅ᴰ D'` and the
--   subsystem relation `D' ◁ U` are both assembled.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L534-L543
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L534-L543

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit

theorem Scott1980.Neighborhood.transfer_empty_iff {cs : List (ℕ × Bool)} {n : ℕ} (hn : ∀ p ∈ cs, p.1 < n) :
    {x ∈ Δ | ∀ p ∈ cs, (p.2 = true ↔ x ∈ X p.1)}.Nonempty ↔
      {y ∈ U.master | ∀ p ∈ cs, (p.2 = true ↔ y ∈ Yseq split X Δ p.1)}.Nonempty := by sorry

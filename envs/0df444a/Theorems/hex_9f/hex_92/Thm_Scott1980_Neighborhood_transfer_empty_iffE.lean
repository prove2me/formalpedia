-- Prove2me | Theorems.hex_9f.hex_92.Thm_Scott1980_Neighborhood_transfer_empty_iffE
-- name    : Scott1980.Neighborhood.transfer_empty_iffE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:11:35.327949+00:00
-- url     : https://prove2.me/theorems/9f9209df-061d-5148-859b-bb1eb1f96fd7
-- title:
--   Neighborhood: transfer empty iff E
-- statement:
--   **The transfer lemma, generalized to `E`.** A finite Boolean combination of the `X i` is
--   non-empty in `D`'s carrier `Δ` iff the *same* Boolean combination of `YseqE E split X Δ i` is
--   non-empty in `E.master`. Mirrors `transfer_empty_iff`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L298-L307
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L298-L307

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_fa.hex_43.Def_Scott1980_Neighborhood_Exercise812cYseq
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α γ : Type*}
variable (E : NeighborhoodSystem γ) (split : Set α → Set γ → Set α → Set γ × Set γ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hEmne : E.master.Nonempty) (hsplit : SplitSpec' E split)
include hΔ hEmne hsplit

theorem Scott1980.Neighborhood.transfer_empty_iffE {cs : List (ℕ × Bool)} {n : ℕ} (hn : ∀ p ∈ cs, p.1 < n) :
    {x ∈ Δ | ∀ p ∈ cs, (p.2 = true ↔ x ∈ X p.1)}.Nonempty ↔
      {y ∈ E.master | ∀ p ∈ cs, (p.2 = true ↔ y ∈ YseqE E split X Δ p.1)}.Nonempty := by sorry

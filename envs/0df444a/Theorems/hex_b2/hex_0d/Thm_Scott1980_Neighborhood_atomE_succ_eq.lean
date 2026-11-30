-- Prove2me | Theorems.hex_b2.hex_0d.Thm_Scott1980_Neighborhood_atomE_succ_eq
-- name    : Scott1980.Neighborhood.atomE_succ_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:15:39.429062+00:00
-- url     : https://prove2.me/theorems/b20dc844-9bdb-476a-acd3-a533abefd21f
-- title:
--   Neighborhood: atom E succ eq
-- statement:
--   **Closed form for `atomE`, generalizing `atomU_succ_eq`**: with `YseqE` in hand, `atomE`
--   satisfies exactly the same recursive description as `genAtom (YseqE E split X Δ) E.master`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L243-L275
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L243-L275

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

theorem Scott1980.Neighborhood.atomE_succ_eq (δ : ℕ → Bool) (n : ℕ) :
    atomE E split X Δ δ (n + 1) =
      atomE E split X Δ δ n ∩
        (if δ n then YseqE E split X Δ n else E.master \ YseqE E split X Δ n) := by sorry

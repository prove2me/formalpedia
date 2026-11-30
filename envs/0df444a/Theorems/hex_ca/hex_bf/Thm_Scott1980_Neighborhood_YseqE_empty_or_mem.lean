-- Prove2me | Theorems.hex_ca.hex_bf.Thm_Scott1980_Neighborhood_YseqE_empty_or_mem
-- name    : Scott1980.Neighborhood.YseqE_empty_or_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:51:26.289757+00:00
-- url     : https://prove2.me/theorems/cabf1569-74e2-5b85-a9d1-c6499565d4f1
-- title:
--   Neighborhood: Yseq E empty or mem
-- statement:
--   `YseqE E split X Δ n` is always either empty or a genuine `E`-neighbourhood: it is a finite
--   union (`Fin n → Bool`) of `atomE` pieces, each of which is `∅` or `E.mem` by `atomE_invariant`, and
--   `E` is closed under such finite unions by `Exercise812c.lean`'s generic `iUnion_mem_or_empty`
--   (needing the extra hypotheses `hEpos`/`hEdiff`, absent from `Theorem88.lean`'s hardcoded
--   `U_iUnion_mem`). Mirrors `Yseq_empty_or_mem`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L465-L471
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812cYseq.lean#L465-L471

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

theorem Scott1980.Neighborhood.YseqE_empty_or_mem (hEpos : E.IsPositive) (hEdiff : E.DiffClosed) (n : ℕ) :
    YseqE E split X Δ n = ∅ ∨ E.mem (YseqE E split X Δ n) := by sorry

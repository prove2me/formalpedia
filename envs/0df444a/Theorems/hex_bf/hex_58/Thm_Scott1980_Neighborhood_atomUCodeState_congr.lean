-- Prove2me | Theorems.hex_bf.hex_58.Thm_Scott1980_Neighborhood_atomUCodeState_congr
-- name    : Scott1980.Neighborhood.atomUCodeState_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:55:26.550802+00:00
-- url     : https://prove2.me/theorems/bf587bba-a247-5fc6-8466-9f92ee46f730
-- title:
--   Neighborhood: atom UCode State congr
-- statement:
--   **Congruence for the whole packed triple**: bit-sources agreeing on `deltaOf` below `n` produce
--   identical `(pos, neg, code)` triples at depth `n` — the code-level analogue of `genAtom_congr`/
--   `atomU_congr`, proved jointly (the three components interact through `atomUCode_succ`'s two
--   `datomDec` checks, which read `atomUPos`/`atomUNeg` at depth `n`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L510-L531
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L510-L531

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCodeState_congr {n : ℕ} :
    ∀ {k k' : ℕ}, (∀ i < n, deltaOf k i = deltaOf k' i) →
      atomUPos P n k = atomUPos P n k' ∧ atomUNeg P n k = atomUNeg P n k' ∧
        atomUCode P n k = atomUCode P n k' := by sorry

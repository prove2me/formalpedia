-- Prove2me | Theorems.hex_75.hex_7f.Thm_CliqueCounting_card_badVertices_lt
-- name    : CliqueCounting.card_badVertices_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:22.027287+00:00
-- url     : https://prove2.me/theorems/757f8b25-fdf9-46db-a8f9-d76a0954c2a1
-- title:
--   Clique Counting: card bad Vertices lt
-- statement:
--   Vertices of `S` with fewer than `d · #T` neighbours in `T` form a set of size `< η · #S`,
--   provided all large subsets of `S` have density at least `d` to `T`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L40-L65
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L40-L65

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem CliqueCounting.card_badVertices_lt {η d : ℝ} (hd : 0 < d) {S T : Finset α} (hT : η * #T ≤ #T)
    (h : ∀ A ⊆ S, η * #S ≤ #A → η * #T ≤ #T → d ≤ G.edgeDensity A T) :
    (#{x ∈ S | (#{y ∈ T | G.Adj x y} : ℝ) < d * #T} : ℝ) < η * #S := by sorry

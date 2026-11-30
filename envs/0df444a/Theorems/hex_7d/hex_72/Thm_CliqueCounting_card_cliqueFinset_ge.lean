-- Prove2me | Theorems.hex_7d.hex_72.Thm_CliqueCounting_card_cliqueFinset_ge
-- name    : CliqueCounting.card_cliqueFinset_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:27.795804+00:00
-- url     : https://prove2.me/theorems/7d729f1b-97af-4790-aff4-78d9443048b3
-- title:
--   Clique Counting: card clique Finset ge
-- statement:
--   **Clique counting lemma.** If `s : Fin r → Finset α` are pairwise disjoint sets of vertices,
--   every two of them `ε`-uniform with edge density at least `d + ε`, and `2 r ε ≤ d ^ (r - 1)`,
--   then `G` has at least `d ^ (r choose 2) / 2 ^ r · ∏ i, #(s i)` cliques of size `r`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L250-L281
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L250-L281

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem CliqueCounting.card_cliqueFinset_ge [Fintype α] [DecidableEq α] {r : ℕ} (s : Fin r → Finset α)
    {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hdisj : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤ #(G.cliqueFinset r) := by sorry

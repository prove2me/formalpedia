-- Prove2me | Theorems.hex_9a.hex_cc.Thm_CliqueCounting_card_transversalCliques_ge
-- name    : CliqueCounting.card_transversalCliques_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:25.392118+00:00
-- url     : https://prove2.me/theorems/9acc49e7-d286-4989-91df-56a225c88458
-- title:
--   Clique Counting: card transversal Cliques ge
-- statement:
--   **Clique counting lemma, robust-density form.** If any two of the parts `s i`, `s j`
--   (`i ≠ j`) have edge density at least `d` between all subsets of relative size at least `η`,
--   `η ≤ 1` and `2 r η ≤ d ^ (r - 1)`, then at least `d ^ (r choose 2) / 2 ^ r` of the tuples in
--   `∏ i, s i` are cliques. (Without `η ≤ 1` the hypothesis on subsets would be vacuous.)
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L218-L224
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L218-L224

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem CliqueCounting.card_transversalCliques_ge {r : ℕ} (s : Fin r → Finset α) {η d : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) (hd : 0 < d) (hηd : 2 * r * η ≤ d ^ (r - 1))
    (hs : ∀ i j, i ≠ j → ∀ A ⊆ s i, ∀ B ⊆ s j, η * #(s i) ≤ #A → η * #(s j) ≤ #B →
      d ≤ G.edgeDensity A B) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} := by sorry

-- Prove2me | Theorems.hex_af.hex_84.Thm_GraphRemoval_card_copies_ge
-- name    : GraphRemoval.card_copies_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:27:24.914729+00:00
-- url     : https://prove2.me/theorems/af84c43a-9e2b-47b3-b09a-ff9b532a7e6b
-- title:
--   Graph Removal: card copies ge
-- statement:
--   **Counting lemma for a fixed graph.** Let `L` be a graph on a finite type `β` with
--   `k = card β` vertices, and `s : β → Finset α` parts of a graph `G` such that for every edge `xy` of
--   `L`, all subsets `A ⊆ s x`, `B ⊆ s y` with `#A ≥ η #(s x)`, `#B ≥ η #(s y)` have edge density at
--   least `d`, where `0 < η ≤ 1`, `0 < d ≤ 1`, `2 k η ≤ d ^ k` and every part has at least `4 k / d ^ k`
--   elements. Then there are at least `(d ^ k / 4) ^ k ∏ₓ #(s x)` injective maps `f : β → α` with
--   `f x ∈ s x` for every `x` that send edges of `L` to edges of `G`.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/RemovalLib/GraphRemoval.lean#L41-L250
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/RemovalLib/GraphRemoval.lean#L41-L250

module
public import Mathlib
public import Definitions.hex_cf.hex_86.Def_StabilityLib_CliqueRemoval
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open GraphRemoval

theorem GraphRemoval.card_copies_ge {α β : Type*} [Fintype β] (L : SimpleGraph β)
    (G : SimpleGraph α) [DecidableRel G.Adj] (s : β → Finset α) {η d : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1) (hηd : 2 * card β * η ≤ d ^ card β)
    (hsize : ∀ x, 4 * card β ≤ d ^ card β * #(s x))
    (hs : ∀ x y, L.Adj x y → ∀ A ⊆ s x, ∀ B ⊆ s y, η * #(s x) ≤ #A → η * #(s y) ≤ #B →
      d ≤ G.edgeDensity A B) :
    (d ^ card β / 4) ^ card β * ∏ x, (#(s x) : ℝ) ≤
      Nat.card {f : β ↪ α // (∀ x, f x ∈ s x) ∧ ∀ x y, L.Adj x y → G.Adj (f x) (f y)} := by sorry

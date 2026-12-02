-- Prove2me | Theorems.hex_a8.hex_39.Thm_TuranStability_Embedding_exists_embedding
-- name    : TuranStability.Embedding.exists_embedding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:47:39.603909+00:00
-- url     : https://prove2.me/theorems/a839017c-a6bb-50b5-a09a-7b88c6b12244
-- title:
--   Embedding: exists embedding
-- statement:
--   **Embedding lemma, robust-density form.** Let `L` be a graph on a finite type `β` with
--   `k = card β` vertices and a proper colouring `c : β → Fin r`. Suppose that for all colours
--   `i ≠ j`, all subsets `A ⊆ s i`, `B ⊆ s j` with `#A ≥ η #(s i)` and `#B ≥ η #(s j)` have edge
--   density at least `d`, where `0 < η ≤ 1`, `0 < d ≤ 1`, `2 k η ≤ d ^ k`, and every part has at least
--   `2 k / d ^ k` vertices. Then there is an injective map `f : β → α` sending each `x` into `s (c x)`
--   and edges of `L` to edges of `G`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Embedding.lean#L38-L182
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Embedding.lean#L38-L182

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_bc.hex_ba.Def_TuranStability_Embedding
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Embedding
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.Embedding.exists_embedding {β : Type*} [Fintype β] (L : SimpleGraph β) {r : ℕ}
    (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y) (s : Fin r → Finset α) {η d : ℝ}
    (hη : 0 < η) (hη₁ : η ≤ 1) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hηd : 2 * card β * η ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hs : ∀ i j, i ≠ j → ∀ A ⊆ s i, ∀ B ⊆ s j, η * #(s i) ≤ #A → η * #(s j) ≤ #B →
      d ≤ G.edgeDensity A B) :
    ∃ f : β → α, Function.Injective f ∧ (∀ x, f x ∈ s (c x)) ∧
      ∀ x y, L.Adj x y → G.Adj (f x) (f y) := by sorry

alias «Embedding».«exists_embedding» := TuranStability.Embedding.exists_embedding

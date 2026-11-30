-- Prove2me | Theorems.hex_a1.hex_9a.Thm_Embedding_isContained_of_isUniform
-- name    : Embedding.isContained_of_isUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:28:22.515208+00:00
-- url     : https://prove2.me/theorems/a19af70d-e811-4f9e-a7e3-313fc796d0c9
-- title:
--   Embedding: is Contained of is Uniform
-- statement:
--   **Embedding lemma, containment form.** Under the hypotheses of
--   `exists_embedding_of_isUniform`, `L` is contained in `G` (`L ⊑ G`, Mathlib's
--   `SimpleGraph.IsContained`).
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Embedding.lean#L208-L217
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/Embedding.lean#L208-L217

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
public import Definitions.hex_70.hex_7d.Def_StabilityLib_Embedding
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open Embedding
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem Embedding.isContained_of_isUniform {β : Type*} [Fintype β]
    (L : SimpleGraph β) {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    (s : Fin r → Finset α) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hεd : 2 * card β * ε ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    L.IsContained G := by sorry

-- Prove2me | Theorems.hex_77.hex_23.Thm_TuranStability_Embedding_isContained_of_isUniform
-- name    : TuranStability.Embedding.isContained_of_isUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:47:40.120601+00:00
-- url     : https://prove2.me/theorems/77233e41-2be0-55bd-bdfd-c0ebf9a8f5ef
-- title:
--   Embedding: is Contained of is Uniform
-- statement:
--   **Embedding lemma, containment form.** Under the hypotheses of
--   `exists_embedding_of_isUniform`, `L` is contained in `G` (`L ⊑ G`, Mathlib's
--   `SimpleGraph.IsContained`).
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Embedding.lean#L208-L217
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Embedding.lean#L208-L217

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

theorem TuranStability.Embedding.isContained_of_isUniform {β : Type*} [Fintype β]
    (L : SimpleGraph β) {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    (s : Fin r → Finset α) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hεd : 2 * card β * ε ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    L.IsContained G := by sorry

alias «Embedding».«isContained_of_isUniform» := TuranStability.Embedding.isContained_of_isUniform

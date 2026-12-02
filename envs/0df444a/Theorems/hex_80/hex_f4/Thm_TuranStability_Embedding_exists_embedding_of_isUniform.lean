-- Prove2me | Theorems.hex_80.hex_f4.Thm_TuranStability_Embedding_exists_embedding_of_isUniform
-- name    : TuranStability.Embedding.exists_embedding_of_isUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:47:40.036326+00:00
-- url     : https://prove2.me/theorems/80f4dc62-1800-5052-918a-deab98e15b12
-- title:
--   Embedding: exists embedding of is Uniform
-- statement:
--   **Embedding lemma, uniform form.** Under the hypotheses of `exists_embedding`, with the
--   robust density condition replaced by: every pair of distinct parts is `ε`-uniform with edge
--   density at least `d + ε`, and `2 k ε ≤ d ^ k`.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Embedding.lean#L187-L203
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/Embedding.lean#L187-L203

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

theorem TuranStability.Embedding.exists_embedding_of_isUniform {β : Type*} [Fintype β]
    (L : SimpleGraph β) {r : ℕ} (c : β → Fin r) (hc : ∀ x y, L.Adj x y → c x ≠ c y)
    (s : Fin r → Finset α) {ε d : ℝ} (hε : 0 < ε) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hεd : 2 * card β * ε ≤ d ^ card β) (hsize : ∀ i, 2 * card β ≤ d ^ card β * #(s i))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    ∃ f : β → α, Function.Injective f ∧ (∀ x, f x ∈ s (c x)) ∧
      ∀ x y, L.Adj x y → G.Adj (f x) (f y) := by sorry

alias «Embedding».«exists_embedding_of_isUniform» := TuranStability.Embedding.exists_embedding_of_isUniform

-- Prove2me | Theorems.hex_61.hex_3e.Thm_TuranStability_CliqueCounting_card_transversalCliques_ge_of_isUniform
-- name    : TuranStability.CliqueCounting.card_transversalCliques_ge_of_isUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T10:47:08.057017+00:00
-- url     : https://prove2.me/theorems/613efdcb-1c8a-5897-b234-3044e2fcc8b9
-- title:
--   Clique Counting: card transversal Cliques ge of is Uniform
-- statement:
--   **Clique counting lemma, uniform form.** If every pair of distinct parts is `ε`-uniform with
--   edge density at least `d + ε`, and `2 r ε ≤ d ^ (r - 1)`, then at least
--   `d ^ (r choose 2) / 2 ^ r` of the tuples in `∏ i, s i` are cliques.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueCounting.lean#L229-L245
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueCounting.lean#L229-L245

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.CliqueCounting.card_transversalCliques_ge_of_isUniform {r : ℕ} (s : Fin r → Finset α) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} := by sorry

alias «CliqueCounting».«card_transversalCliques_ge_of_isUniform» := TuranStability.CliqueCounting.card_transversalCliques_ge_of_isUniform

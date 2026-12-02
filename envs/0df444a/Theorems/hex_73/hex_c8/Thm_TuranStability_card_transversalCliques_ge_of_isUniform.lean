-- Prove2me | Theorems.hex_73.hex_c8.Thm_TuranStability_card_transversalCliques_ge_of_isUniform
-- name    : TuranStability.card_transversalCliques_ge_of_isUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:23.6444+00:00
-- url     : https://prove2.me/theorems/73c847a1-bdfd-56fb-acbf-c93cb2f15782
-- title:
--   Turan Stability: card transversal Cliques ge of is Uniform
-- statement:
--   **Clique counting lemma, uniform form.** If every pair of distinct parts is `ε`-uniform with
--   edge density at least `d + ε`, and `2 r ε ≤ d ^ (r - 1)`, then at least
--   `d ^ (r choose 2) / 2 ^ r` of the tuples in `∏ i, s i` are cliques.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L92-L98
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L92-L98

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_61.hex_3e.Thm_TuranStability_CliqueCounting_card_transversalCliques_ge_of_isUniform

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.card_transversalCliques_ge_of_isUniform {r : ℕ} (s : Fin r → Finset α) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} := by sorry

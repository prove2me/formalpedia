-- Prove2me | Theorems.hex_6c.hex_39.Thm_TuranStability_card_transversalCliques_ge
-- name    : TuranStability.card_transversalCliques_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:08:23.6643+00:00
-- url     : https://prove2.me/theorems/6c39844a-439f-5220-adbf-e95d89530f72
-- title:
--   Turan Stability: card transversal Cliques ge
-- statement:
--   **Clique counting lemma, robust-density form.** If any two of the parts `s i`, `s j`
--   (`i ≠ j`) have edge density at least `d` between all subsets of relative size at least `η`,
--   `η ≤ 1` and `2 r η ≤ d ^ (r - 1)`, then at least `d ^ (r choose 2) / 2 ^ r` of the tuples in
--   `∏ i, s i` are cliques. (Without `η ≤ 1` the hypothesis on subsets would be vacuous.)
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L81-L87
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/Solution.lean#L81-L87

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_2c.hex_00.Thm_TuranStability_CliqueCounting_card_transversalCliques_ge

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem TuranStability.card_transversalCliques_ge {r : ℕ} (s : Fin r → Finset α) {η d : ℝ} (hη : 0 < η)
    (hη₁ : η ≤ 1) (hd : 0 < d) (hηd : 2 * r * η ≤ d ^ (r - 1))
    (hs : ∀ i j, i ≠ j → ∀ A ⊆ s i, ∀ B ⊆ s j, η * #(s i) ≤ #A → η * #(s j) ≤ #B →
      d ≤ G.edgeDensity A B) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} := by sorry

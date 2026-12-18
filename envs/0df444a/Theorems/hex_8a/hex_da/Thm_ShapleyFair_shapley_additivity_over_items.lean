-- Prove2me | Theorems.hex_8a.hex_da.Thm_ShapleyFair_shapley_additivity_over_items
-- name    : ShapleyFair.shapley_additivity_over_items
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:17.701334+00:00
-- url     : https://prove2.me/theorems/8ada85ed-6c33-552c-adbb-4108fb50251f
-- title:
--   Section 4.1 — Shapley value additivity over items
-- statement:
--   For nonnegative linear valuations, every agent's Shapley value for the full welfare game is the sum of its per-item Shapley values.
--
--   Differences from the source: none.
-- source:
--   arXiv:2606.16743v1, Shapley value additivity over items, p. 15

import Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel

noncomputable section

open scoped BigOperators

namespace ShapleyFair

/-- Section 4.1: Shapley value is additive over items for linear valuations. -/
theorem shapley_additivity_over_items {n m : ℕ} (hn : 0 < n)
    (a : Fin n → Fin m → ℝ) (ha : ∀ i e, 0 ≤ a i e) :
    ∀ i, shapleyValue (linearInstance a) i = ∑ e, itemShapley (fun j => a j e) i := by sorry

end ShapleyFair

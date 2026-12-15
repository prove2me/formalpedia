-- Prove2me | Theorems.hex_99.hex_67.Thm_XYSort_inversion_weight
-- name    : XYSort.inversion_weight
-- status  : Proved
-- author  : @orz
-- created : 2026-12-15T19:39:45.956841+00:00
-- url     : https://prove2.me/theorems/9967b4f5-cc0d-595a-b7b4-1c5ab4e72b98
-- title:
--   Section 3.2 — Weight of inversions
-- statement:
--   A collection of inverted pairs with distinct left endpoints and distinct right endpoints has size at most twice the total reciprocal-distance weight of all inversions.
-- source:
--   https://zamir.prof/pub/xysort.pdf

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

theorem XYSort.inversion_weight {n : ℕ} (r : Fin n → ℕ)
    (M : Finset (Fin n × Fin n))
    (hinv : ∀ p ∈ M, p.1 < p.2 ∧ r p.2 < r p.1)
    (hl : Set.InjOn Prod.fst (↑M : Set (Fin n × Fin n)))
    (hr : Set.InjOn Prod.snd (↑M : Set (Fin n × Fin n))) :
    (M.card : ℝ) ≤ 2 * ∑ i : Fin n, ∑ j : Fin n,
      if i < j ∧ r j < r i then (((j.val - i.val : ℕ) : ℝ))⁻¹ else 0 := by sorry

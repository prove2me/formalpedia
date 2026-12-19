-- Prove2me | Theorems.hex_88.hex_39.Thm_MounirSy_DensePerfectRulers
-- name    : MounirSy.DensePerfectRulers
-- status  : Proved
-- author  : @NeedMoCompute
-- created : 2026-12-19T16:25:31.727143+00:00
-- url     : https://prove2.me/theorems/88391351-7831-5141-aa7b-30496dd45b5d
-- title:
--   Dense infinite rulers with exact differences and bounded sums
-- statement:
--   For every integer g at least two there is a single set S of nonnegative integers with exactly g representations of each positive difference, at most g unordered representations of every sum including the diagonal, and limsup |S ∩ [0,N)| / √N at least √(g−1). For g ≥ 3 this improves the lower bound √(g/2) in O'Bryant, On the Thickness of Infinite Generalized Sidon Sets, I, Theorem 3 (arXiv:2606.28651v3).
-- source:
--   https://github.com/MounirSY4/mathematical-research/blob/v1.9.0/results/019-infinite-rulers/InfiniteRulers.lean#L1154

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

theorem MounirSy.DensePerfectRulers :
    ∀ g : ℕ, 2 ≤ g → ∃ S : Set ℕ,
      (∀ d : ℕ, 0 < d → ∃ D : Finset ℕ, D.card = g ∧
        ∀ x, x ∈ D ↔ x ∈ S ∧ x+d ∈ S) ∧
      (∀ n : ℕ, ∀ A : Finset ℕ,
        (∀ a ∈ A, a ∈ S ∧ 2*a ≤ n ∧ n-a ∈ S) → A.card ≤ g) ∧
      ∀ c : ℝ, 0 ≤ c → c < Real.sqrt ((g-1:ℕ):ℝ) →
        ∀ t : ℕ, ∃ N > t, ∃ B : Finset ℕ,
          (∀ x, x ∈ B ↔ x < N ∧ x ∈ S) ∧ c * Real.sqrt N < (B.card : ℝ) := by sorry

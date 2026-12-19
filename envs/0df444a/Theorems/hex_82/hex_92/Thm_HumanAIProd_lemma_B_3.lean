-- Prove2me | Theorems.hex_82.hex_92.Thm_HumanAIProd_lemma_B_3
-- name    : HumanAIProd.lemma_B_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:47:36.948425+00:00
-- url     : https://prove2.me/theorems/8292ad24-bd3f-5612-a7c0-a12851917b3b
-- title:
--   Lemma B.3 — exchange-of-summation inequality for ratios of partial sums of products
-- statement:
--   Let $x_1,\dots,x_N$ and $y_1,\dots,y_N$ be nonnegative reals with $x_i\ge y_i$ for all $i$. If $\sum_{m=1}^N\prod_{i=1}^mx_i>0$ and $\sum_{m=1}^N\prod_{i=1}^my_i>0$, then for every $k\in[N]$
--   $$\frac{\sum_{m=1}^k\prod_{i=1}^mx_i}{\sum_{m=1}^N\prod_{i=1}^mx_i}\le\frac{\sum_{m=1}^k\prod_{i=1}^my_i}{\sum_{m=1}^N\prod_{i=1}^my_i}.$$
--
--   Differences from the source:
--   - encoding: x₁, …, x_N and y₁, …, y_N → sequences x, y : ℕ → ℝ used at indices 1, …, N; reason: same data
-- source:
--   Ali Aouad, Thodoris Lykouris and Huiying Zhong, Human-AI Productivity Paradoxes: Modeling the Interplay of Skill, Effort, and AI Assistance, arXiv:2605.11350v2, Lemma B.3, p. 29

import Mathlib

namespace HumanAIProd

/-- Lemma B.3 (arXiv:2605.11350v2, p. 29). If `x₁, …, x_N` and `y₁, …, y_N` are nonnegative with
`x_i ≥ y_i` for all `i`, then for every `k ∈ [N]`
`(∑_{m=1}^k ∏_{i=1}^m x_i)/(∑_{m=1}^N ∏_{i=1}^m x_i) ≤ (∑_{m=1}^k ∏_{i=1}^m y_i)/(∑_{m=1}^N ∏_{i=1}^m y_i)`,
provided both denominators are strictly positive. -/
theorem lemma_B_3 (N : ℕ) (x y : ℕ → ℝ)
    (hxy : ∀ i ∈ Finset.Icc 1 N, 0 ≤ y i ∧ y i ≤ x i)
    (hx : 0 < ∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, x i)
    (hy : 0 < ∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, y i)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
    (∑ m ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc 1 m, x i) /
        (∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, x i) ≤
      (∑ m ∈ Finset.Icc 1 k, ∏ i ∈ Finset.Icc 1 m, y i) /
        (∑ m ∈ Finset.Icc 1 N, ∏ i ∈ Finset.Icc 1 m, y i) := by sorry

end HumanAIProd

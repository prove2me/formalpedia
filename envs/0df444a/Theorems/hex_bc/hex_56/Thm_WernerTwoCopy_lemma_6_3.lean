-- Prove2me | Theorems.hex_bc.hex_56.Thm_WernerTwoCopy_lemma_6_3
-- name    : WernerTwoCopy.lemma_6_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:12.078742+00:00
-- url     : https://prove2.me/theorems/bc569490-9b83-592a-b127-9009418bf5e5
-- title:
--   Lemma 6.3 — Lagrange identity $r\sum\delta_i^2-(\sum\delta_i)^2=\sum_{i<j}(\delta_i-\delta_j)^2\ge0$
-- statement:
--   For real numbers $\delta_1,\dots,\delta_r$,
--
--   $$
--   r\sum_{i=1}^r\delta_i^2-\Big(\sum_{i=1}^r\delta_i\Big)^2=\sum_{1\le i<j\le r}(\delta_i-\delta_j)^2\ge0 ,
--   $$
--
--   and equality (the value $0$) is reached for $\delta_1=\cdots=\delta_r$. It closes the proof of Theorem A as a sum of squares.
--
--   Differences from the source:
--   - encoding: $\sum_{1\le i<j\le r}$ → double sum over all $i,j$ of $(\delta_i-\delta_j)^2$ if $i<j$ and $0$ otherwise; reason: same terms
--   - encoding: real numbers $\delta_1,\dots,\delta_r$, $r\ge1$ implicit → $r\in\mathbb N$, $r=0$ included; reason: at $r=0$ every sum is empty and all three clauses read $0=0$; $r\ge1$ is a special case
-- source:
--   Fraser, Huber, Pozsgay, Vona, On the two-copy distillability of Werner states and a new partial trace inequality, arXiv:2607.24309v1, Lemma 6.3, Eq. (30), p. 6

import Mathlib


open Matrix
open scoped ComplexOrder

namespace WernerTwoCopy

/-- **Lemma 6.3** (Lagrange variance identity), arXiv:2607.24309v1, p. 6, Eq. (30). For real
`δ_1, …, δ_r`: `r Σ δ_i² − (Σ δ_i)² = Σ_{1 ≤ i < j ≤ r} (δ_i − δ_j)² ≥ 0`, with equality when
`δ_1 = ⋯ = δ_r`. -/
theorem lemma_6_3 (r : ℕ) (δ : Fin r → ℝ) :
    ((r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2 =
        ∑ i, ∑ j, if i < j then (δ i - δ j) ^ 2 else 0) ∧
    0 ≤ (r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2 ∧
    ((∀ i j, δ i = δ j) → (r : ℝ) * ∑ i, δ i ^ 2 - (∑ i, δ i) ^ 2 = 0) := by sorry

end WernerTwoCopy

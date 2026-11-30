-- Prove2me | Theorems.hex_a9.hex_dd.Thm_RecoveryStorage3SUM_Tradeoff_attempt_partition_union
-- name    : RecoveryStorage3SUM.Tradeoff.attempt_partition_union
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:05:03.353172+00:00
-- url     : https://prove2.me/theorems/a9dd759a-f376-51f4-9457-6ab8b2e8f116
-- title:
--   Section 4.1: $K\le c\log n$ partitions each failing w.p. $\le 1/\log^2 n$ ⟹ attempt fails w.p. $\le c/\log n$
-- statement:
--   Union bound over the partitions of one attempt, from Section 4.1 (after Lemma 4.3), p.11.
--
--   Let $(\Omega,\mu)$ be a probability space, let $n>1$, $c\in\mathbb R$, and let $K\in\mathbb N$ with $K\le c\log n$. If $\mathrm{Fail}_0,\dots,\mathrm{Fail}_{K-1}$ are events with $\mu(\mathrm{Fail}_k)\le1/\log^2n$ for every $k$, then
--
--   $$\mu\Bigl(\bigcup_{k\in[K]}\mathrm{Fail}_k\Bigr)\le\frac{c}{\log n}.$$
--
--   Here $\mathrm{Fail}_k$ is the event that partition $k$ of an attempt fails the load check $\sum_{i,r}d_{i,r}^2\le2n^2\log^2n$. By Lemma 4.3 and Markov's inequality each such event has probability at most $1/\log^2n$. With $K=\Theta(\log n)$ partitions per run, each attempt passes with probability $1-O(1/\log n)$, which is the statement of the paper.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1 ('By Lemma 4.3 and Markov's inequality, a fixed partition fails the load check with probability at most 1/log^2 n. A union bound over the K partitions makes each attempt pass with probability 1-O(1/log n)'), p.11

import Mathlib
open MeasureTheory

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 4.1, p.11 ("a fixed partition fails the load check with probability at most
`1/log² n`. A union bound over the `K` partitions makes each attempt pass with probability
`1 - O(1/log n)`"): if each of `K ≤ c log n` partitions fails with probability at most
`1/log² n`, then some partition fails with probability at most `c / log n`. -/
theorem attempt_partition_union {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (K : ℕ) (Fail : Fin K → Set Ω) (n c : ℝ) (hn : 1 < n)
    (hF : ∀ k, μ.real (Fail k) ≤ 1 / Real.log n ^ 2) (hK : (K : ℝ) ≤ c * Real.log n) :
    μ.real (⋃ k, Fail k) ≤ c / Real.log n := by sorry

end RecoveryStorage3SUM.Tradeoff

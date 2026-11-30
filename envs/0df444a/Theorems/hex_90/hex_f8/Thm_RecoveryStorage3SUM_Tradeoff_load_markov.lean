-- Prove2me | Theorems.hex_90.hex_f8.Thm_RecoveryStorage3SUM_Tradeoff_load_markov
-- name    : RecoveryStorage3SUM.Tradeoff.load_markov
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:38:23.401917+00:00
-- url     : https://prove2.me/theorems/90f80410-9621-4f60-b834-be9da357a234
-- title:
--   Load check fails with probability at most $1/\log^2 n$ (Markov after Lemma 4.3)
-- statement:
--   Markov step after Lemma 4.3, p.11.
--
--   Let $(\Omega,\mu)$ be a probability space (the joint randomness of the prime and the partition), let $n>1$, and let $X\ge0$ be an integrable random variable; in the paper $X=\sum_{i,r}d_{i,r}^2$ is the total squared load of a fixed partition. If $\mathbb E[X]\le2n^2$ (Lemma 4.3), then
--
--   $$\Pr\bigl[X\ge2n^2\log^2 n\bigr]\le\frac{1}{\log^2 n}.$$
--
--   Hence a fixed partition fails the load check $\sum_{i,r}d_{i,r}^2\le2n^2\log^2 n$ (line 7 of Algorithm 1) with probability at most $1/\log^2 n$. A union bound over the $K$ partitions then makes each preprocessing attempt pass with probability $1-O(1/\log n)$.
--
--   **Formalization Note** $\log$ is the natural logarithm, and the probability is `μ.real`. The event $X\ge2n^2\log^2 n$ contains the failure event $X>2n^2\log^2 n$, so the bound covers the failure probability.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, paragraph after Lemma 4.3 (Markov's inequality), p.11; Algorithm 1 line 7

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

open MeasureTheory

/-- After Lemma 4.3, p.11: if the load `X = ∑_{i,r} d_{i,r}²` of a partition has expectation at most
`2n²`, Markov's inequality shows that it fails the load check `X ≤ 2 n² log² n` (line 7 of
Algorithm 1) with probability at most `1 / log² n`. -/
theorem load_markov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X μ) (n : ℝ) (hn : 1 < n)
    (hE : ∫ ω, X ω ∂μ ≤ 2 * n ^ 2) :
    μ.real {ω | 2 * n ^ 2 * Real.log n ^ 2 ≤ X ω} ≤ 1 / Real.log n ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff

-- Prove2me | Theorems.hex_74.hex_cc.Thm_RecoveryStorage3SUM_Tradeoff_isolation_param
-- name    : RecoveryStorage3SUM.Tradeoff.isolation_param
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:39:08.883871+00:00
-- url     : https://prove2.me/theorems/74cc5bb3-c9cd-5d2e-bcc6-f8984a05ca11
-- title:
--   Lemma 4.7: isolation probability $\ge 1/3$ per partition, $\le n^{-c}$ failure over $K$ partitions
-- statement:
--   Proof of Lemma 4.7 (coordinate discovery): isolation probability, p.12.
--
--   Fix a first coordinate $a$ occurring in $M_r$ and a partition. Each of the other $m$ first coordinates of $M_r$ lies in $a$'s part with probability at most $2/L$. Let $n>0$, and suppose
--
--   $$m\le 2n^{\delta}\log^2 n\qquad\text{and}\qquad L\ge 6n^{\delta}\log^2 n,$$
--
--   the first by Observation 4.5 and Lemma 4.6. Then:
--
--   1. The union-bound lower bound on the probability that $a$ is isolated is at least $1/3$:
--   $$1-m\cdot\frac2L\ \ge\ 1-\frac{4n^{\delta}\log^2 n}{L}\ \ge\ \frac13.$$
--   2. If the number $K$ of independent partitions satisfies $K\log(3/2)\ge c\log n$, then the probability that $a$ is isolated in none of them is at most
--   $$\Bigl(1-\frac13\Bigr)^{K}\le n^{-c}.$$
--
--   A union bound over the at most $n$ first coordinates then gives Lemma 4.7 with high probability.
--
--   **Formalization Note** $\log$ is the natural logarithm and $n^{-c}$ is the real power; the probabilistic events are abstracted into the numerical bounds that the proof uses.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.2, proof of Lemma 4.7, p.12

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.7, p.12: with at most `m ≤ 2 n^δ log² n` other first coordinates, each in `a`'s
part with probability at most `2/L`, and `L ≥ 6 n^δ log² n`, the union bound gives isolation
probability at least `1 - m · 2/L ≥ 1/3`; over `K ≥ c log n / log(3/2)` independent partitions the
probability of never being isolated is at most `(1 - 1/3)^K ≤ n^{-c}`. -/
theorem isolation_param (n δ m L c : ℝ) (K : ℕ) (hn : 0 < n)
    (hm : m ≤ 2 * n ^ δ * Real.log n ^ 2) (hL0 : 0 < L) (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L)
    (hK : c * Real.log n ≤ K * Real.log (3 / 2)) :
    1 / 3 ≤ 1 - m * (2 / L) ∧ (1 - 1 / 3 : ℝ) ^ K ≤ n ^ (-c) := by sorry

end RecoveryStorage3SUM.Tradeoff

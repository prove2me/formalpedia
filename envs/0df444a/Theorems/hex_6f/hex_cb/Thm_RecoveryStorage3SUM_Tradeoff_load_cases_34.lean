-- Prove2me | Theorems.hex_6f.hex_cb.Thm_RecoveryStorage3SUM_Tradeoff_load_cases_34
-- name    : RecoveryStorage3SUM.Tradeoff.load_cases_34
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:07:25.457287+00:00
-- url     : https://prove2.me/theorems/6fcbbbf4-ebcb-47d3-9e02-6b308c217085
-- title:
--   Lemma 4.3, cases 3 and 4: contributions $\kappa n^{1+\delta}/\log^2 n$ and $\le\kappa n^2/(3\log^4 n)$
-- statement:
--   Contributions of cases 3 and 4 in the proof of Lemma 4.3 (load expectation), p.11.
--
--   Let $n>1$ and $\kappa\ge0$, and let $\rho=\kappa/(n^{2-\delta}\log^2 n)$ be the collision probability of two distinct values modulo the run's prime (Lemma 2.2). Let the number of parts satisfy $L\ge6n^{\delta}\log^2 n$. Then:
--
--   1. (case 3: $a=a'$, $a+b\ne a'+b'$, at most $n^3$ triples) $$n^3\rho=\frac{\kappa\,n^{1+\delta}}{\log^2 n};$$
--   2. (case 4: $a\ne a'$, $a+b\ne a'+b'$, at most $n^4$ quadruples, each counted with the extra probability $2/L$ that $a,a'$ share a part) $$n^4\rho\cdot\frac2L\le\frac{\kappa\,n^2}{3\log^4 n}.$$
--
--   The case-3 contribution is $O(n^{1+\delta}/\log^2 n)$, which is at most $n^2/3$ for $\delta<1$ and large $n$. The case-4 contribution is at most $n^2/3$ as soon as $\kappa\le\log^4 n$. Together with cases 1 and 2, this gives $\mathbb E\bigl[\sum_{i,r}d_{i,r}^2\bigr]\le2n^2$.
--
--   **Formalization Note** Powers of $n$ are real powers; $\log$ is the natural logarithm.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, cases 3 and 4, p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, cases 3 and 4, p.11: with collision probability `κ/(n^{2-δ} log² n)`,
the at most `n³` triples of case 3 contribute `κ n^{1+δ} / log² n`, and the at most `n⁴` quadruples
of case 4 (with the extra factor `2/L`, `L ≥ 6 n^δ log² n`) contribute at most
`κ n² / (3 log⁴ n)`. -/
theorem load_cases_34 (n δ κ L : ℝ) (hn : 1 < n) (hκ : 0 ≤ κ)
    (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L) :
    n ^ (3 : ℝ) * (κ / (n ^ (2 - δ) * Real.log n ^ 2)) = κ * n ^ (1 + δ) / Real.log n ^ 2 ∧
      n ^ (4 : ℝ) * (κ / (n ^ (2 - δ) * Real.log n ^ 2)) * (2 / L) ≤
        κ * n ^ (2 : ℝ) / (3 * Real.log n ^ 4) := by sorry

end RecoveryStorage3SUM.Tradeoff

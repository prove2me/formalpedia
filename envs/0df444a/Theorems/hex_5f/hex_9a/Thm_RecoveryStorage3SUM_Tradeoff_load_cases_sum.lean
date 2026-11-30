-- Prove2me | Theorems.hex_5f.hex_9a.Thm_RecoveryStorage3SUM_Tradeoff_load_cases_sum
-- name    : RecoveryStorage3SUM.Tradeoff.load_cases_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:01:50.240217+00:00
-- url     : https://prove2.me/theorems/5f9a704c-71c1-5f55-9116-dd34ccbda112
-- title:
--   Lemma 4.3: the four case contributions sum to at most $2n^2$
-- statement:
--   Summation of the four cases in the proof of Lemma 4.3 (load expectation), p.11.
--
--   The proof of Lemma 4.3 splits $\mathbb E\bigl[\sum_{i,r}d_{i,r}^2\bigr]$ into four contributions $e_1,\dots,e_4$. Suppose that $L>0$ with
--
--   $$L\ge6n^{\delta}\log^2 n,$$
--
--   and that
--
--   1. $e_1\le n^2$ (case 1: $a=a'$, $b=b'$);
--   2. $e_2\le\frac2L\cdot n^{\delta}\log^2 n\cdot n^2$ (case 2: same part, common light unmarked sum);
--   3. $e_3\le n^2/3$ and $e_4\le n^2/3$ (cases 3 and 4: congruent distinct sums).
--
--   Then $e_2\le n^2/3$, and
--
--   $$e_1+e_2+e_3+e_4\le2n^2.$$
--
--   This is the final step of Lemma 4.3. Via Markov's inequality, it feeds the load check of Algorithm 1.
--
--   **Formalization Note** The contributions are real numbers; the probabilistic bounds for each case are hypotheses.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3 (case 2 bound and the final sum), p.11

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.3, p.11: with `L ≥ 6 n^δ log² n` parts, the case-2 contribution
`(2/L) · n^δ log² n · n²` is at most `n²/3`; together with case 1 (`≤ n²`) and cases 3, 4
(`≤ n²/3` each) the expected total load is at most `2 n²`. -/
theorem load_cases_sum (n δ L e1 e2 e3 e4 : ℝ) (hL0 : 0 < L)
    (hL : 6 * n ^ δ * Real.log n ^ 2 ≤ L) (h1 : e1 ≤ n ^ 2)
    (h2 : e2 ≤ 2 / L * (n ^ δ * Real.log n ^ 2) * n ^ 2) (h3 : e3 ≤ n ^ 2 / 3)
    (h4 : e4 ≤ n ^ 2 / 3) :
    e2 ≤ n ^ 2 / 3 ∧ e1 + e2 + e3 + e4 ≤ 2 * n ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff

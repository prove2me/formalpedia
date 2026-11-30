-- Prove2me | Theorems.hex_b5.hex_cb.Thm_RecoveryStorage3SUM_Tradeoff_heavy_miss
-- name    : RecoveryStorage3SUM.Tradeoff.heavy_miss
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:22:14.545692+00:00
-- url     : https://prove2.me/theorems/b5cb8e99-ed38-5fe3-ba0b-5dac7926c3c1
-- title:
--   Heavy values are missed by the sample with probability $n^{-3\log n}$
-- statement:
--   Proof of Lemma 4.1 (heavy values are hit by the sample), p.10.
--
--   Let $n>0$, let $\delta\in\mathbb R$, and let $c$ be a value in $A+B$ whose multiplicity $\mathrm{count}(c)$ satisfies $0\le \mathrm{count}(c)\le n$ and the heaviness condition $\mathrm{count}(c)\ge n^{\delta}\log^2 n$. Let $R$ be a sample of $|R|=k$ independently and uniformly chosen indices, with $k\ge 3n^{1-\delta}$. The probability that $R$ contains none of the $\mathrm{count}(c)$ witnesses of $c$ is $(1-\mathrm{count}(c)/n)^{k}$, and
--
--   $$\Bigl(1-\frac{\mathrm{count}(c)}{n}\Bigr)^{k}\le e^{-k\,\mathrm{count}(c)/n}\le e^{-3\log^2 n}=n^{-3\log n}.$$
--
--   This is the chain of estimates in the proof of Lemma 4.1; a union bound over the at most $n^2$ values of $A+B$ then shows that, with high probability, every heavy value is covered by the sample.
--
--   **Formalization Note** The three inequalities/identities are stated as a conjunction for real parameters; $\log$ is the natural logarithm and $n^{-3\log n}$ is the real power.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4, proof of Lemma 4.1, p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.1, p.10: a heavy value `c` (with `count(c) ≥ n^δ log² n`) is missed by a
sample `R` of size `|R| ≥ 3 n^{1-δ}` with probability at most
`(1 - count(c)/n)^{|R|} ≤ e^{-|R| count(c)/n} ≤ e^{-3 log² n} = n^{-3 log n}`. -/
theorem heavy_miss (n δ cnt : ℝ) (k : ℕ) (hn : 0 < n) (hc0 : 0 ≤ cnt) (hcn : cnt ≤ n)
    (hk : 3 * n ^ (1 - δ) ≤ k) (hcnt : n ^ δ * Real.log n ^ 2 ≤ cnt) :
    (1 - cnt / n) ^ k ≤ Real.exp (-(k * cnt / n)) ∧
      Real.exp (-(k * cnt / n)) ≤ Real.exp (-(3 * Real.log n ^ 2)) ∧
      Real.exp (-(3 * Real.log n ^ 2)) = n ^ (-(3 * Real.log n)) := by sorry

end RecoveryStorage3SUM.Tradeoff

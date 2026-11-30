-- Prove2me | Theorems.hex_86.hex_b9.Thm_RecoveryStorage3SUM_Tradeoff_heavy_targets_bound
-- name    : RecoveryStorage3SUM.Tradeoff.heavy_targets_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:01:44.929482+00:00
-- url     : https://prove2.me/theorems/86b9111b-6911-5235-a511-68971f06f4b6
-- title:
--   Section 1.1: at most $n^{2-\delta}/\log^2 n$ heavy targets
-- statement:
--   The number of heavy targets, from Section 1.1 ('The number of heavy targets is thus at most $\tilde O(n^{2-\delta})$'), p.4, with the threshold of Section 3.
--
--   Let $A,B\subseteq\mathbb Z$ be finite with $|A|,|B|\le n$, where $n>1$, and let $\delta\in\mathbb R$. For $s\in\mathbb Z$ let $\mathrm{count}(s)=|\{(a,b)\in A\times B: a+b=s\}|=|\{a\in A: s-a\in B\}|$. If $H\subseteq\mathbb Z$ is a finite set of heavy values, i.e. $\mathrm{count}(s)\ge n^\delta\log^2n$ for every $s\in H$, then
--
--   $$|H|\le\frac{n^{2-\delta}}{\log^2n}.$$
--
--   Each pair of $A\times B$ has exactly one sum, so the counts of distinct values add up to at most $|A||B|\le n^2$. This bound is the reason the heavy set, and the marked set that replaces it, has size $\tilde O(n^{2-\delta})$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 1.1 ('The number of heavy targets is thus at most O~(n^{2-delta})'), p.4; heavy threshold count(c) ≥ n^delta log^2 n, Section 3, p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 1.1, p.4 ("The number of heavy targets is thus at most `Õ(n^{2-δ})`"): if
`|A|, |B| ≤ n` and every `s ∈ H` is heavy, `count(s) = |{a ∈ A : s - a ∈ B}| ≥ n^δ log² n`,
then `|H| ≤ n^{2-δ} / log² n`. -/
theorem heavy_targets_bound (A B H : Finset ℤ) (n δ : ℝ) (hn : 1 < n) (hA : (A.card : ℝ) ≤ n)
    (hB : (B.card : ℝ) ≤ n)
    (hH : ∀ s ∈ H, n ^ δ * Real.log n ^ 2 ≤ ((A.filter (fun a => s - a ∈ B)).card : ℝ)) :
    (H.card : ℝ) ≤ n ^ (2 - δ) / Real.log n ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff

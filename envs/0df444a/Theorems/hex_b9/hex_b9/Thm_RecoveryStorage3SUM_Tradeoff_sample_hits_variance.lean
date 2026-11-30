-- Prove2me | Theorems.hex_b9.hex_b9.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_variance
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_variance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:04:09.791277+00:00
-- url     : https://prove2.me/theorems/b9b91fcb-da5f-5301-a193-3fc90b96ebb8
-- title:
--   Lemma 4.1: $\operatorname{Var}|R\cap W|=mw(N-w)(N-m)/(N^2(N-1))$
-- statement:
--   The variance of the number of witnesses in the random sample of Lemma 4.1 (p.10).
--
--   Let $W\subseteq U$ be finite sets with $|U|=N\ge2$ and $|W|=w$, and let $m\le N$. For a uniformly random $m$-element subset $R\subseteq U$, the number $X=|R\cap W|$ of sampled elements of $W$ satisfies
--
--   $$\mathbb E[X^2]-(\mathbb E X)^2=\frac{m\,w\,(N-w)\,(N-m)}{N^2\,(N-1)} .$$
--
--   Here the expectations are averages over all $\binom Nm$ subsets. In Lemma 4.1 ($N=n$, $w=\mathrm{count}(c)$, $m=|R|$) this is the variance of the number of sampled witnesses of a heavy value $c$. It is at most the mean $mw/N$, so by Chebyshev's inequality the number of sampled witnesses concentrates around $|R|\,\mathrm{count}(c)/n\ge3\log^2n$; in particular it is positive with probability $1-O(1/\log^2n)$, an elementary counterpart to the exponential miss bound.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (random sample R of size 3n^{1-δ}, heavy values c), p.10; variance of the hypergeometric number of sampled witnesses

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Variance of the number of witnesses in the sample `R` of Lemma 4.1 (p.10): for `W ⊆ U` with
`|U| = N ≥ 2`, `|W| = w`, and a uniformly random `m`-subset `R` of `U` (`m ≤ N`), the number
`X = |R ∩ W|` satisfies `E[X²] - (E X)² = m w (N - w)(N - m) / (N² (N - 1))`. -/
theorem sample_hits_variance {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ)
    (hm : m ≤ U.card) (hN : 2 ≤ U.card) :
    (∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ) ^ 2) / (U.card.choose m : ℝ) -
        ((∑ R ∈ U.powersetCard m, ((R ∩ W).card : ℝ)) / (U.card.choose m : ℝ)) ^ 2 =
      (m : ℝ) * W.card * ((U.card : ℝ) - W.card) * ((U.card : ℝ) - m) /
        ((U.card : ℝ) ^ 2 * ((U.card : ℝ) - 1)) := by sorry

end RecoveryStorage3SUM.Tradeoff

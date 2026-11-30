-- Prove2me | Theorems.hex_5c.hex_b5.Thm_RecoveryStorage3SUM_Tradeoff_sample_law_total
-- name    : RecoveryStorage3SUM.Tradeoff.sample_law_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:23:09.639699+00:00
-- url     : https://prove2.me/theorems/5cb56389-cb40-5256-8f47-d0c6ae5f309a
-- title:
--   Lemma 4.1: $\sum_{j\le m}\binom wj\binom{N-w}{m-j}=\binom Nm$
-- statement:
--   The hypergeometric law of the number of sampled witnesses in Lemma 4.1 (p.10) is a probability distribution.
--
--   Let $W\subseteq U$ be finite sets with $|U|=N$ and $|W|=w$, and let $m\in\mathbb N$. Then
--
--   $$\sum_{j=0}^{m}\binom wj\binom{N-w}{m-j}=\binom Nm .$$
--
--   This is Vandermonde's identity, read as a statement about the random sample of Lemma 4.1. The term $\binom wj\binom{N-w}{m-j}$ counts the $m$-subsets $R\subseteq U$ that contain exactly $j$ of the $w$ witnesses of a value $c$, so dividing by $\binom Nm$ shows that the probabilities $\Pr[|R\cap W|=j]$, $j=0,\dots,m$, sum to $1$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (uniformly random sample R of size |R|), p.10; normalization of the hypergeometric law (Vandermonde)

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- The hypergeometric law of the number of sampled witnesses (Lemma 4.1, p.10) is a probability
distribution: for `W ⊆ U` and every `m`,
`∑_{j ≤ m} C(|W|, j) · C(|U| - |W|, m - j) = C(|U|, m)` (Vandermonde's identity). -/
theorem sample_law_total {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), W.card.choose j * (U.card - W.card).choose (m - j) =
      U.card.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff

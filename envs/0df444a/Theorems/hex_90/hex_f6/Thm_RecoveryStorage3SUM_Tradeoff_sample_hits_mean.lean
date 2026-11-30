-- Prove2me | Theorems.hex_90.hex_f6.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_mean
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:37.478211+00:00
-- url     : https://prove2.me/theorems/90f66995-d9f0-5473-8208-8735d7a5f47f
-- title:
--   Lemma 4.1: $\mathbb E|R\cap W|=m|W|/|U|$ (counting form)
-- statement:
--   The expected number of witnesses in the random sample of Lemma 4.1 (p.10), in counting form.
--
--   Let $W\subseteq U$ be finite sets and $m\in\mathbb N$. Summing over all $m$-element subsets $R\subseteq U$,
--
--   $$|U|\cdot\sum_{R\subseteq U,\ |R|=m}|R\cap W|\;=\;m\,|W|\binom{|U|}{m}.$$
--
--   Equivalently, a uniformly random $m$-subset $R$ of $U$ satisfies $\mathbb E\,|R\cap W|=m|W|/|U|$. In Lemma 4.1, $U$ is the set of $n$ indices, $W$ is the set of $\mathrm{count}(c)$ witnesses of a heavy value $c$, and $m=|R|$. The expected number of sampled witnesses is then $|R|\,\mathrm{count}(c)/n$, which is $\ge 3\log^2n$ for $|R|\ge3n^{1-\delta}$ and $\mathrm{count}(c)\ge n^{\delta}\log^2n$; this mean governs the exponent in the miss bound $e^{-|R|\mathrm{count}(c)/n}$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (random sample R of size 3n^{1-δ}, heavy values with count(c) ≥ n^δ log² n), p.10; mean of the hypergeometric number of sampled witnesses

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Expected number of witnesses in the sample `R` of Lemma 4.1 (p.10), in counting form: for a
witness set `W ⊆ U` and `m`-subsets `R` of `U`,
`(∑_R |R ∩ W|) · |U| = m · |W| · C(|U|, m)`, i.e. `E|R ∩ W| = m |W| / |U|`. -/
theorem sample_hits_mean {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m : ℕ) :
    (∑ R ∈ U.powersetCard m, (R ∩ W).card) * U.card = m * W.card * U.card.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff

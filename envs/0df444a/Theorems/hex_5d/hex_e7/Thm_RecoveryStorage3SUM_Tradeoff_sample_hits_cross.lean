-- Prove2me | Theorems.hex_5d.hex_e7.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_cross
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_cross
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:13.426138+00:00
-- url     : https://prove2.me/theorems/5de798fe-8531-50ff-a1e7-28d09ecad9d2
-- title:
--   Lemma 4.1: $\mathbb E[|R\cap W||R\cap W'|]=m(m-1)ww'/(N(N-1))$ for disjoint $W,W'$
-- statement:
--   The mixed moment of the numbers of sampled witnesses of two values with disjoint witness sets, for the random sample of Lemma 4.1 (p.10), in counting form.
--
--   Let $W,W'\subseteq U$ be disjoint finite sets with $|U|=N$, $|W|=w$ and $|W'|=w'$, and let $m\in\mathbb N$. For an $m$-element subset $R\subseteq U$ put $X=|R\cap W|$ and $X'=|R\cap W'|$. Then
--
--   $$N(N-1)\sum_{R\subseteq U,\ |R|=m}X\,X'\;=\;m(m-1)\,w\,w'\binom Nm .$$
--
--   Equivalently, for a uniformly random $m$-subset, $\mathbb E[XX']=\dfrac{m(m-1)\,w\,w'}{N(N-1)}$. Since $\frac{m-1}{N-1}\le\frac mN$, this is at most $\mathbb EX\cdot\mathbb EX'$. So in Lemma 4.1, the numbers of sampled witnesses of two values $c\neq c'$ whose witness sets are disjoint are negatively correlated.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (random sample R marks heavy values via their witnesses), p.10; mixed moment / negative correlation for disjoint witness sets

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Mixed moment of the numbers of sampled witnesses of two values with disjoint witness sets
(Lemma 4.1, p.10), in counting form: for disjoint `W, W' ⊆ U` and `m`-subsets `R` of `U`,
`(∑_R |R ∩ W| |R ∩ W'|) · |U|(|U| - 1) = m(m - 1) |W| |W'| C(|U|, m)`, i.e.
`E[X_W X_{W'}] = m(m-1) |W| |W'| / (N(N-1)) ≤ E X_W · E X_{W'}`. -/
theorem sample_hits_cross {α : Type} [DecidableEq α] (U W W' : Finset α) (hW : W ⊆ U)
    (hW' : W' ⊆ U) (hd : Disjoint W W') (m : ℕ) :
    (∑ R ∈ U.powersetCard m, (R ∩ W).card * (R ∩ W').card) * (U.card * (U.card - 1)) =
      m * (m - 1) * (W.card * W'.card) * U.card.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff

-- Prove2me | Theorems.hex_6a.hex_b2.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_factorial2
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_factorial2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:02:20.131674+00:00
-- url     : https://prove2.me/theorems/6ab2462e-01df-5bdb-b336-e3d2d775f1de
-- title:
--   Lemma 4.1: $\mathbb E[X(X-1)]=m(m-1)w(w-1)/(N(N-1))$ for sampled witnesses
-- statement:
--   The second factorial moment of the number of witnesses in the random sample of Lemma 4.1 (p.10), in counting form.
--
--   Let $W\subseteq U$ be finite sets with $|U|=N$ and $|W|=w$, let $m\in\mathbb N$, and for an $m$-element subset $R\subseteq U$ put $X(R)=|R\cap W|$. Then
--
--   $$N(N-1)\sum_{R\subseteq U,\ |R|=m}X(R)\bigl(X(R)-1\bigr)\;=\;m(m-1)\,w(w-1)\binom Nm .$$
--
--   Equivalently, for a uniformly random $m$-subset, $\mathbb E[X(X-1)]=\dfrac{m(m-1)\,w(w-1)}{N(N-1)}$. Together with $\mathbb EX=mw/N$, this gives the variance of the hypergeometric number of sampled witnesses of a heavy value $c$ in Lemma 4.1 ($N=n$, $w=\mathrm{count}(c)$, $m=|R|$), and with it a Chebyshev-type concentration of that number around its mean.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (random sample R, heavy values c), p.10; second factorial moment of the hypergeometric number of sampled witnesses

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Second factorial moment of the number of witnesses in the sample `R` of Lemma 4.1 (p.10), in
counting form: for `W ⊆ U` and `m`-subsets `R` of `U`, with `X = |R ∩ W|`,
`(∑_R X (X - 1)) · |U|(|U| - 1) = m(m - 1) · |W|(|W| - 1) · C(|U|, m)`, i.e.
`E[X(X-1)] = m(m-1)|W|(|W|-1) / (|U|(|U|-1))`. -/
theorem sample_hits_factorial2 {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U)
    (m : ℕ) :
    (∑ R ∈ U.powersetCard m, (R ∩ W).card * ((R ∩ W).card - 1)) * (U.card * (U.card - 1)) =
      m * (m - 1) * (W.card * (W.card - 1)) * U.card.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff

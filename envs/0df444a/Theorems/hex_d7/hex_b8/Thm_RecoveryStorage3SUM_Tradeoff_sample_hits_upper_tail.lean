-- Prove2me | Theorems.hex_d7.hex_b8.Thm_RecoveryStorage3SUM_Tradeoff_sample_hits_upper_tail
-- name    : RecoveryStorage3SUM.Tradeoff.sample_hits_upper_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:17:19.202573+00:00
-- url     : https://prove2.me/theorems/d7b8f5d1-97f3-5919-8193-f2ec7004ab33
-- title:
--   Lemma 4.1: $\Pr[|R\cap W|\ge k]\le\binom mk\binom wk/\binom Nk$
-- statement:
--   An upper tail bound for the number of witnesses in the random sample of Lemma 4.1 (p.10), in counting form.
--
--   Let $W\subseteq U$ be finite sets with $|U|=N$ and $|W|=w$, and let $m,k\in\mathbb N$. For an $m$-element subset $R\subseteq U$ put $X(R)=|R\cap W|$. Then
--
--   $$\binom Nk\cdot\bigl|\{R\subseteq U:\ |R|=m,\ X(R)\ge k\}\bigr|\ \le\ \binom mk\binom wk\binom Nm,$$
--
--   that is, for a uniformly random $m$-subset, $\Pr[X\ge k]\le\binom mk\binom wk\big/\binom Nk$.
--
--   In Lemma 4.1 ($N=n$, $w=\mathrm{count}(c)$, $m=|R|$), $X$ is the number of sampled witnesses of a value $c$, with mean $\mu=|R|\,\mathrm{count}(c)/n$. The bound is at most about $\mu^k/k!$, so the number of sampled witnesses of a light value rarely exceeds a few times its mean.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, Lemma 4.1 (random sample R, values c with count(c) witnesses), p.10; Markov bound on binomial moments of the hypergeometric count

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Upper tail of the number of witnesses in the sample `R` of Lemma 4.1 (p.10), in counting form:
for `W ⊆ U`, `m`-subsets `R` of `U` and every `k`,
`#{R : |R ∩ W| ≥ k} · C(|U|, k) ≤ C(m, k) · C(|W|, k) · C(|U|, m)`, i.e.
`Pr[|R ∩ W| ≥ k] ≤ C(m, k) C(w, k) / C(N, k)`. -/
theorem sample_hits_upper_tail {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U)
    (m k : ℕ) :
    ((U.powersetCard m).filter (fun R => k ≤ (R ∩ W).card)).card * U.card.choose k ≤
      m.choose k * W.card.choose k * U.card.choose m := by sorry

end RecoveryStorage3SUM.Tradeoff

-- Prove2me | Theorems.hex_da.hex_2c.Thm_RecoveryStorage3SUM_Tradeoff_heavy_samples
-- name    : RecoveryStorage3SUM.Tradeoff.heavy_samples
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:59:30.854901+00:00
-- url     : https://prove2.me/theorems/da2cbf7c-de43-5b1a-a850-6d56da53d775
-- title:
--   Lemma 4.1: samples missing some heavy value number $\le|H|\binom{|A|-\theta}{m}$
-- statement:
--   Bad samples for the marked set, union bound of Lemma 4.1 in counting form, Section 4.1, p.10.
--
--   Let $A\subseteq\mathbb Z$ be finite, let $H$ be a finite set of heavy values, and for each $c\in H$ let $W_c\subseteq A$ be its set of witnesses, $W_c=\{a\in A:\ c-a\in B\}$, with $|W_c|=\mathrm{count}(c)\ge\theta$. Then for every $m$,
--
--   $$\bigl|\{R\subseteq A:\ |R|=m,\ \exists\,c\in H\ \ R\cap W_c=\emptyset\}\bigr|\le|H|\cdot\binom{|A|-\theta}{m}.$$
--
--   A heavy value $c$ is marked iff the sample $R$ meets $W_c$. So the left side counts the samples of size $m$ that leave some heavy value unmarked. Dividing by $\binom{|A|}{m}$ and using lemma avoid_prob, a uniformly random sample of size $|R|=3n^{1-\delta}$ fails with probability at most $|H|\,(1-\theta/n)^{|R|}\le n^2\cdot n^{-3\log n}$ for $\theta=n^\delta\log^2 n$. This is the union bound over at most $n^2$ values in the proof of Lemma 4.1.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.1 ('the probability that it contains none of them is at most ... A union bound over the at most n^2 values in A+B completes the proof'), p.10

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Lemma 4.1, union bound in counting form, p.10: if every heavy value `c ∈ H` has a
witness set `W c ⊆ A` of size at least `θ` (`W c = {a ∈ A : c - a ∈ B}`, `θ = n^δ log² n`), then the
`m`-subsets `R ⊆ A` that leave some heavy value unmarked (miss its witnesses) number at most
`|H| · C(|A| - θ, m)`. -/
theorem heavy_samples (A H : Finset ℤ) (W : ℤ → Finset ℤ) (m θ : ℕ)
    (hW : ∀ c ∈ H, W c ⊆ A ∧ θ ≤ (W c).card) :
    ((A.powersetCard m).filter (fun R => ∃ c ∈ H, Disjoint R (W c))).card ≤
      H.card * (A.card - θ).choose m := by sorry

end RecoveryStorage3SUM.Tradeoff

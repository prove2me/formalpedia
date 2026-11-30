-- Prove2me | Theorems.hex_4a.hex_76.Thm_RecoveryStorage3SUM_Tradeoff_miss_with_replacement
-- name    : RecoveryStorage3SUM.Tradeoff.miss_with_replacement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:36:24.827158+00:00
-- url     : https://prove2.me/theorems/4a763e88-d8e1-404a-b17b-10afedb06f72
-- title:
--   Lemma 4.1 with replacement: $\Pr[\text{miss }W]=(1-w/n)^m\le e^{-mw/n}$
-- statement:
--   The marking step of Lemma 4.1 (p.10) for a sample drawn with replacement.
--
--   Let $A$ be a finite nonempty set with $n=|A|$, let $W\subseteq A$ with $w=|W|$, and let $m\ge0$. Consider the $n^m$ sequences $(f_1,\dots,f_m)\in A^m$, i.e. the outcomes of $m$ independent uniform draws from $A$. Then:
--
--   1. exactly $(n-w)^m$ of them avoid $W$, i.e. have $f_i\notin W$ for all $i$;
--   2. the fraction of avoiding sequences satisfies
--   $$\Bigl(\frac{n-w}{n}\Bigr)^m=\Bigl(1-\frac wn\Bigr)^m\le e^{-mw/n}.$$
--
--   In the proof of Lemma 4.1, $W$ is the set of the $\mathrm{count}(c)$ elements $a\in A$ with $c-a\in B$ for a heavy value $c$, and $c$ is marked if and only if the sample hits $W$. The paper draws $R$ as a uniform subset of size $|R|=3n^{1-\delta}$ and bounds the miss probability by $(1-\mathrm{count}(c)/n)^{|R|}\le e^{-|R|\,\mathrm{count}(c)/n}$. This statement shows that the same bound holds, with equality in the first step, if $R$ is instead drawn with replacement. So Lemma 4.1 does not depend on how the sample is drawn.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.1 ('the probability that it contains none of them is at most (1 - count(c)/n)^{|R|} <= e^{-|R| count(c)/n}'), p.10; variant for sampling with replacement

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Variant of the proof of Lemma 4.1, p.10, for a sample drawn *with* replacement: among the
`|A|^m` sequences of `m` independent uniform draws from `A`, exactly `(|A| - |W|)^m` avoid a fixed
set `W ⊆ A`, and this fraction is `(1 - |W|/|A|)^m ≤ e^{-m |W| / |A|}` — the same bound as for the
uniform `m`-subset `R` used in the paper. -/
theorem miss_with_replacement {α : Type} [DecidableEq α] (A W : Finset α) (hW : W ⊆ A) (m : ℕ)
    (hA : 0 < A.card) :
    ((Fintype.piFinset (fun _ : Fin m => A)).filter (fun f => ∀ i, f i ∉ W)).card =
        (A.card - W.card) ^ m ∧
      (((A.card - W.card : ℕ) : ℝ) / A.card) ^ m ≤ Real.exp (-(m * W.card : ℝ) / A.card) := by sorry

end RecoveryStorage3SUM.Tradeoff

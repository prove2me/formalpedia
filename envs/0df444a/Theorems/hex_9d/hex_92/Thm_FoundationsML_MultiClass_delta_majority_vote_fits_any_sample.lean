-- Prove2me | Theorems.hex_9d.hex_92.Thm_FoundationsML_MultiClass_delta_majority_vote_fits_any_sample
-- name    : FoundationsML.MultiClass.delta_majority_vote_fits_any_sample
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:52:36.917587+00:00
-- url     : https://prove2.me/theorems/9d9246d8-803d-5c51-b5ea-8ff508ceac8a
-- title:
--   A vote of $2m$ delta/constant functions fits any $m$-point sample, with margin exactly $1/m$
-- statement:
--   This is the construction of Section 5.4 of Schapire, Freund, Bartlett and Lee, *Boosting the margin* (Ann. Statist. 1998, p. 20). It shows that averaging very simple base classifiers can fit any training sample, but only with a tiny margin.
--
--   **Setting.**
--
--   1. The base classifiers are the real-valued functions $X\to\{-1,+1\}$ given by the constants $\pm1$ and the delta functions $\delta^+_a=\mathbf 1[\cdot=a]-\mathbf 1[\cdot\ne a]$ and $\delta^-_a=-\delta^+_a$, $a\in X$.
--   2. The sample consists of $m$ **distinct** points $x_1,\dots,x_m\in X$ with labels $y_1,\dots,y_m\in\{-1,+1\}$.
--
--   **Statement.** There are $2m$ base classifiers $v_1,\dots,v_{2m}$ such that, for every $j$,
--   $$
--   \sum_{k=1}^{2m}v_k(x_j)=2y_j .
--   $$
--   Consequently the averaged classifier $f=\frac1{2m}\sum_kv_k$ classifies every training example correctly, with margin exactly
--   $$
--   y_jf(x_j)=\frac1m .
--   $$
--
--   The classifiers are, for each $i$, the delta function equal to $y_i$ at $x_i$ and $-y_i$ elsewhere, together with $m_+$ copies of $+1$ and $m_-$ copies of $-1$, where $m_\pm$ are the numbers of positive and negative examples. Fitting is possible for every labeling, so these averaged rules are too rich to generalize. Their margin is $1/m$, which is why the margin bounds of the paper correctly predict poor generalization here.
--
--   **Formalization Note.** Labels are Boolean, with $y_j=\mathrm{true}$ read as $+1$. Distinctness of the sample points is the hypothesis that $x$ is injective.
-- source:
--   Schapire, Freund, Bartlett, Lee, Boosting the margin: a new explanation for the effectiveness of voting methods, Ann. Statist. 26(5):1651-1686, 1998, Section 5.4 'Why averaging can increase complexity', p. 20 (construction of at most 2m delta and constant functions whose majority vote is correct on the whole training sample, and the remark that the margin is of size O(1/m))

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem delta_majority_vote_fits_any_sample {X : Type*} [DecidableEq X] (m : ℕ) (x : Fin m → X)
    (hx : Function.Injective x) (y : Fin m → Bool) :
    ∃ v : Fin (2 * m) → X → ℝ,
      (∀ k, v k ∈ ({fun _ => 1, fun _ => -1} ∪
        Set.range (fun a : X => fun z => if z = a then (1 : ℝ) else -1) ∪
        Set.range (fun a : X => fun z => if z = a then (-1 : ℝ) else 1))) ∧
      (∀ j, ∑ k, v k (x j) = 2 * (if y j then (1 : ℝ) else -1)) ∧
      ∀ j, (if y j then (1 : ℝ) else -1) * ((1 / (2 * m : ℝ)) * ∑ k, v k (x j)) = 1 / m := by sorry

end FoundationsML.MultiClass

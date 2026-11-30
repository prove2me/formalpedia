-- Prove2me | Theorems.hex_92.hex_65.Thm_FoundationsML_MultiClass_relative_chernoff_empirical_inversion
-- name    : FoundationsML.MultiClass.relative_chernoff_empirical_inversion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:56:07.381141+00:00
-- url     : https://prove2.me/theorems/9265b7ad-26c4-44d0-8790-0f19572b629e
-- title:
--   Empirical inversion of the relative Chernoff bound: $p\le\hat p+\sqrt{2\hat p\ln(1/\delta)/m}+2\ln(1/\delta)/m$ (Mansour–McAllester, Lemma 6 and Corollary 7)
-- statement:
--   This is the deterministic core of Lemma 6 and Corollary 7 of Mansour and McAllester, *Generalization Bounds for Decision Trees* (COLT 2000). The relative Chernoff bound gives, with probability at least $1-\delta$ over a sample of size $m$,
--   $$
--   p-\hat p\le\sqrt{\frac{2p\ln(1/\delta)}{m}},
--   $$
--   which involves the unknown probability $p$. The lemma below turns any such inequality into a bound that depends only on the observed frequency $\hat p$.
--
--   Let $m>0$, $p\ge0$, $\hat p\ge0$ and $L\ge0$ (in the source $L=\ln(1/\delta)$), and assume
--   $$
--   p-\hat p\le\sqrt{\frac{2pL}{m}}.
--   $$
--   Then:
--
--   1. (the root of the quadratic $mp^2-(2m\hat p+2L)p+m\hat p^2\le0$)
--   $$
--   p\le\hat p+\frac Lm+\sqrt{\frac{2\hat pL}{m}+\frac{L^2}{m^2}};
--   $$
--   2. (Lemma 6)
--   $$
--   p\le\hat p+\sqrt{\frac{2\hat pL}{m}}+\frac{2L}{m};
--   $$
--   3. (Corollary 7) if moreover $\hat p=k/m$ with $k>0$ (in the source, $k=|S_A|$ is the number of sample points satisfying a predicate $A$ and $m=|S|$), then
--   $$
--   p-\hat p\le\hat p\left[\sqrt{\frac{2L}{k}}+\frac{2L}{k}\right].
--   $$
--
--   Combined with a union bound over predicates, part 3 controls the probability mass of every node of a decision tree in terms of its observed sample count. Mansour and McAllester use it to bound the reach probabilities of leaves in their root-fragment bound (Theorem 3).
--
--   **Formalization Note** All quantities are real numbers. The probabilistic statement (with probability at least $1-\delta$) is the composition of this deterministic implication with the relative Chernoff bound.
-- source:
--   Mansour and McAllester, Generalization Bounds for Decision Trees, COLT 2000, pp. 69-74, https://www.learningtheory.org/colt2000/papers/MansourMcAllester.pdf, Section 4, Lemma 6 (p. 72) and Corollary 7 (pp. 72-73), deterministic algebraic step of the proofs

import Mathlib

namespace FoundationsML.MultiClass

theorem relative_chernoff_empirical_inversion (p ph L m : ℝ) (hm : 0 < m) (hp : 0 ≤ p) (hph : 0 ≤ ph) (hL : 0 ≤ L)
    (h : p - ph ≤ Real.sqrt (2 * p * L / m)) :
    -- the root of the quadratic `m p² - (2 m p̂ + 2 L) p + m p̂² ≤ 0`
    p ≤ ph + L / m + Real.sqrt (2 * ph * L / m + L ^ 2 / m ^ 2) ∧
    -- Lemma 6
    p ≤ ph + Real.sqrt (2 * ph * L / m) + 2 * L / m ∧
    -- Corollary 7: with `p̂ = k / m` and `k > 0`
    (∀ k : ℝ, 0 < k → ph = k / m →
      p - ph ≤ ph * (Real.sqrt (2 * L / k) + 2 * L / k)) := by sorry

end FoundationsML.MultiClass

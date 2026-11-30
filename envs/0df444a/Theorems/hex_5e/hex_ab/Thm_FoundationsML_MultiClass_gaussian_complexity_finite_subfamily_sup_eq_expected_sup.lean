-- Prove2me | Theorems.hex_5e.hex_ab.Thm_FoundationsML_MultiClass_gaussian_complexity_finite_subfamily_sup_eq_expected_sup
-- name    : FoundationsML.MultiClass.gaussian_complexity_finite_subfamily_sup_eq_expected_sup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:50:53.643268+00:00
-- url     : https://prove2.me/theorems/5eab1c66-a39a-5acd-8546-a4c4db218255
-- title:
--   Bounded classes: $\sup_{F\subseteq V\text{ finite}}\mathbb E\max_F|n^{-1}\sum g_iv_i|=\mathbb E\sup_V|n^{-1}\sum g_iv_i|$
-- statement:
--   For bounded classes, the two usual ways of defining the conditional Gaussian complexity agree: the supremum, over finite subfamilies, of the expected maximum equals the expectation of the supremum over the whole class. This justifies reading the finite-subfamily bounds in the proof of Theorem 13 of Koltchinskii and Panchenko, where $G_n(\mathcal F)=\mathbb E\|n^{-1}\sum_ig_i\delta_{X_i}\|_{\mathcal F}$, as bounds on the genuine expectation.
--
--   Fix $n\ge1$ and represent functions by their value vectors on the sample, $v=(f(X_1),\dots,f(X_n))\in\mathbb R^n$. Let $V\subseteq\mathbb R^n$ be bounded and let $g_1,\dots,g_n$ be i.i.d. standard Gaussian variables. Then
--   $$
--   \sup_{F\subseteq V\ \text{finite}}\ \mathbb E\max_{v\in F}\Big|\frac1n\sum_{i=1}^ng_iv_i\Big|\;=\;\mathbb E\sup_{v\in V}\Big|\frac1n\sum_{i=1}^ng_iv_i\Big| .
--   $$
--
--   The right-hand side is well defined because, for bounded $V$, the supremum is a Lipschitz function of $g$. The equality transfers results stated with the finite-subfamily complexity, such as [neural_network_gaussian_complexity_recursion_zero_sigmoid](p2m:theorem/878e5be3-b7ca-5c1f-beca-daa81848a453), to the expectation of the supremum, and conversely.
--
--   **Formalization Note** The left-hand side is an `ENNReal` supremum of lower Lebesgue integrals over `Finset`s contained in $V$, with the maximum written as `Finset.sup` of `ENNReal.ofReal` values. The right-hand side is `ENNReal.ofReal` of the Bochner integral of `⨆ v : V`. For $V=\emptyset$ both sides are $0$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 6, proof of Theorem 13, pp. 29-30 (Gaussian complexity G_n(F) = E||n^{-1} sum g_i delta_{X_i}||_F of a class, used with suprema over infinite classes)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory ProbabilityTheory Finset
open scoped Pointwise
theorem gaussian_complexity_finite_subfamily_sup_eq_expected_sup (n : ℕ) (hn : 0 < n) (V : Set (Fin n → ℝ)) (hV : Bornology.IsBounded V) :
    (⨆ (s : Finset (Fin n → ℝ)) (_ : ↑s ⊆ V),
        ∫⁻ g, s.sup (fun h => ENNReal.ofReal |(1 / (n : ℝ)) * ∑ i, g i * h i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) =
      ENNReal.ofReal (∫ g, (⨆ v : V, |(1 / (n : ℝ)) * ∑ i, g i * (v : Fin n → ℝ) i|)
          ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)) := by sorry

end FoundationsML.MultiClass

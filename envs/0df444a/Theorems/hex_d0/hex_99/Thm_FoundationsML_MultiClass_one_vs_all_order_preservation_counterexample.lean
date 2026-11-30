-- Prove2me | Theorems.hex_d0.hex_99.Thm_FoundationsML_MultiClass_one_vs_all_order_preservation_counterexample
-- name    : FoundationsML.MultiClass.one_vs_all_order_preservation_counterexample
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:30.115129+00:00
-- url     : https://prove2.me/theorems/d0999eb4-05f6-5de3-9616-87935b5dbc60
-- title:
--   Counterexample to Zhang's Thms 9-10: $\varphi(x)=e^{-x}+x$ meets all hypotheses but one-vs-all minimizer is $f=0$ (not ISC)
-- statement:
--   This is a counterexample to Theorems 9 and 10 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3) on the one-versus-all method.
--
--   **Zhang's statements.** For the one-versus-all formulation, Eq. (14), the conditional risk is, Eq. (15),
--   $$
--   W(q,f)=\sum_{c=1}^K\big[q_c\,\varphi(f_c)+(1-q_c)\,\varphi(-f_c)\big].
--   $$
--   Theorem 9 states: *"Assume that $\varphi$ is convex, bounded below, differentiable, and $\varphi(z)<\varphi(-z)$ when $z>0$. Consider any $q\in\Lambda_K$ and $f$ such that $W(q,f)=W^\ast(q)$. If $q_i<q_j$, we have $f_i<f_j$."* Theorem 10 concludes that, under the same assumptions, the method is infinite-sample consistent (ISC). The proof of Theorem 9 begins: *"Note that the assumptions imply that $\varphi'(0)<0$."* That implication is false.
--
--   **The counterexample.** Let
--   $$
--   \varphi(x)=e^{-x}+x .
--   $$
--
--   1. $\varphi$ is convex, differentiable, bounded below (by $1$), and $\varphi(z)<\varphi(-z)$ for every $z>0$, since $\varphi(-z)-\varphi(z)=2\sinh z-2z$. Yet $\varphi'(0)=0$.
--   2. For every $K$ and every probability vector $q\in\Lambda_K$, the zero score vector $f=0$ minimizes $W(q,\cdot)$ over $\mathbb R^K$, and it is the unique minimizer.
--   3. Consequently, if $q_i<q_j$ and $f$ minimizes $W(q,\cdot)$, then $f_i=f_j$. This contradicts the conclusion $f_i<f_j$ of Theorem 9.
--   4. For every label $i$ there is a minimizer $f$ with $f_i=\max_kf_k$, namely $f=0$. So $\inf\{W(q,f):f_i=\sup_kf_k\}=W^\ast(q)$ even when $q_i<\max_kq_k$. This violates the ISC condition, so Theorem 10 fails as well.
--
--   The one-versus-all surrogate built from this loss carries no information about which class is most likely: every class-conditional problem is solved by the score $0$. The assumption that is actually needed is $\varphi'(0)<0$, which Zhang's proof uses; it holds for the usual losses, e.g. the logistic, exponential and least-squares losses. A corrected version of Theorem 9 with this extra hypothesis is a separate platform theorem.
--
--   **Formalization Note.** Probability vectors are encoded by $q_c\ge0$ and $\sum_cq_c=1$, and labels are `Fin K`.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.3, Eqs. (14)-(15), Theorem 9 (and its proof's claim 'the assumptions imply phi'(0) < 0') and Theorem 10

import Mathlib

namespace FoundationsML.MultiClass

open Finset Real

theorem one_vs_all_order_preservation_counterexample :
    let φ : ℝ → ℝ := fun x => Real.exp (-x) + x
    (ConvexOn ℝ Set.univ φ ∧ Differentiable ℝ φ ∧ BddBelow (Set.range φ) ∧
      (∀ z : ℝ, 0 < z → φ z < φ (-z)) ∧ deriv φ 0 = 0) ∧
    ∀ (K : ℕ) (q : Fin K → ℝ), (∀ c, 0 ≤ q c) → ∑ c, q c = 1 →
      let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, (q c * φ (f c) + (1 - q c) * φ (-f c))
      (∀ g, W 0 ≤ W g) ∧ (∀ f, (∀ g, W f ≤ W g) → f = 0) ∧
      (∀ i j : Fin K, q i < q j → ∀ f, (∀ g, W f ≤ W g) → f i = f j) ∧
      (∀ i : Fin K, ∃ f : Fin K → ℝ, (∀ k, f k ≤ f i) ∧ ∀ g, W f ≤ W g) := by sorry

end FoundationsML.MultiClass

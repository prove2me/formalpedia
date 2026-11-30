-- Prove2me | Theorems.hex_96.hex_8a.Thm_FoundationsML_MultiClass_constrained_comparison_convex_isc
-- name    : FoundationsML.MultiClass.constrained_comparison_convex_isc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:21:30.642387+00:00
-- url     : https://prove2.me/theorems/968a7be5-53f6-5ec5-aec1-d9209e8f1db6
-- title:
--   Constrained comparison with convex $\varphi$, $\varphi'(0)<0$ is ISC: $\inf_{f\in\Omega,\,f_i=\max f}W(q,f)>W^\ast(q)$ (Zhang, Theorem 8)
-- statement:
--   This is Theorem 8 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.2), in full generality. The constrained comparison method (12) is infinite-sample consistent for every convex binary loss that is bounded below, differentiable on $(-\infty,0]$ and has $\varphi'(0)<0$. Examples include the SVM hinge loss $\varphi(z)=(1-z)_+$, which gives the multicategory SVM of Lee, Lin and Wahba, as well as the logistic, exponential and squared-hinge losses.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ be convex and bounded below, differentiable at every $z\le0$, with $\varphi'(0)<0$. For class probabilities $q\in\Lambda_K$ ($q_c\ge0$, $\sum_cq_c=1$), the conditional risk of formulation (12) is, Eq. (13),
--   $$
--   W(q,f)=\sum_{c=1}^K(1-q_c)\,\varphi(-f_c),\qquad f\in\Omega=\Big\{f\in\mathbb R^K:\ \sum_kf_k=0\Big\},
--   $$
--   and $W^\ast(q)=\inf_{f\in\Omega}W(q,f)$.
--
--   **Statement.** If $q_i<q_j$, there is $\eta>0$ such that every $f\in\Omega$ with $f_i=\max_kf_k$ satisfies
--   $$
--   W(q,f)\ \ge\ W^\ast(q)+\eta .
--   $$
--   In other words,
--   $$
--   \inf\{W(q,f):\ f\in\Omega,\ f_i=\textstyle\sup_kf_k\}>W^\ast(q).
--   $$
--
--   This is the inequality established in Zhang's proof. Since it holds for every class $i$ whose probability is not maximal, it is precisely infinite-sample consistency of (12) on $\Omega$ with respect to the $0$–$1$ loss (9).
--
--   **Formalization Note.** The conclusion is phrased as: for each such $f$ there is $g\in\Omega$ with $W(q,g)+\eta\le W(q,f)$. Differentiability is assumed only on $(-\infty,0]$, as in the paper, so the hinge loss is covered.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, pp. 1233-1235, Theorem 8 and its proof (formulation (12), risk (13), loss (9))

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem constrained_comparison_convex_isc {K : ℕ} (φ : ℝ → ℝ) (hcv : ConvexOn ℝ Set.univ φ) (hbdd : BddBelow (Set.range φ))
    (hdiff : ∀ z ≤ 0, DifferentiableAt ℝ φ z) (hφ' : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) (i j : Fin K) (hij : q i < q j) :
    ∃ η > 0, ∀ f : Fin K → ℝ, ∑ k, f k = 0 → (∀ k, f k ≤ f i) →
      ∃ g : Fin K → ℝ, ∑ k, g k = 0 ∧
        ∑ c, (1 - q c) * φ (-g c) + η ≤ ∑ c, (1 - q c) * φ (-f c) := by sorry

end FoundationsML.MultiClass

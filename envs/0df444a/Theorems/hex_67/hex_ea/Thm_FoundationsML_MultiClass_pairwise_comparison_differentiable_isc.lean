-- Prove2me | Theorems.hex_67.hex_ea.Thm_FoundationsML_MultiClass_pairwise_comparison_differentiable_isc
-- name    : FoundationsML.MultiClass.pairwise_comparison_differentiable_isc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:43:10.211948+00:00
-- url     : https://prove2.me/theorems/67ea2703-98dc-5f91-9d22-58361b1b7e5e
-- title:
--   Pairwise comparison with differentiable $\varphi$ is ISC: $\inf_{f_i\ge f_j}W(q,f)>W^\ast(q)$ for $q_i<q_j$ (Zhang, Theorem 6)
-- statement:
--   This is Theorem 6 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.1): the pairwise comparison method with a differentiable, non-negative, non-increasing loss is infinite-sample consistent.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ satisfy:
--
--   1. $\varphi$ is differentiable;
--   2. $\varphi\ge0$;
--   3. $\varphi$ is non-increasing;
--   4. $\varphi'(0)<0$.
--
--   For class weights $q=(q_1,\dots,q_K)$ with $q_c\ge0$ and scores $f\in\mathbb R^K$, the conditional risk of the pairwise comparison formulation, Eq. (10), is
--   $$
--   W(q,f)=\sum_{c=1}^Kq_c\sum_{k=1}^K\varphi(f_c-f_k),\qquad W^\ast(q)=\inf_{g\in\mathbb R^K}W(q,g).
--   $$
--
--   **Statement.** If $q_i<q_j$, then there is $\eta>0$ such that every $f$ with $f_i\ge f_j$ satisfies
--   $$
--   W(q,f)\ \ge\ W^\ast(q)+\eta .
--   $$
--   Equivalently,
--   $$
--   \inf\{W(q,f):\ f\in\mathbb R^K,\ f_i\ge f_j\}>W^\ast(q).
--   $$
--
--   This is exactly the inequality Zhang proves for Theorem 6. It gives ISC on $\Omega=\mathbb R^K$ with respect to the $0$–$1$ loss (9). If class $i$ is not of maximal conditional probability, take $j$ with $q_j=\max_kq_k>q_i$. Every $f$ predicting $i$ (so $f_i=\max_kf_k\ge f_j$) has conditional risk at least $\eta$ above the optimum.
--
--   **Formalization Note.** The conclusion is stated as: for every $f$ with $f_j\le f_i$ there is $g$ with $W(q,g)+\eta\le W(q,f)$. This avoids writing the infimum. The weights need not sum to one.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, pp. 1232-1233, Theorem 6 and its proof (formulation (10), loss (9))

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem pairwise_comparison_differentiable_isc {K : ℕ} (φ : ℝ → ℝ) (hφ0 : ∀ z, 0 ≤ φ z) (hφm : Antitone φ)
    (hφd : ∀ z, DifferentiableAt ℝ φ z) (hφ' : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq : ∀ c, 0 ≤ q c) (i j : Fin K) (hij : q i < q j) :
    ∃ η > 0, ∀ f : Fin K → ℝ, f j ≤ f i →
      ∃ g : Fin K → ℝ, ∑ c, q c * ∑ k, φ (g c - g k) + η ≤ ∑ c, q c * ∑ k, φ (f c - f k) := by sorry

end FoundationsML.MultiClass

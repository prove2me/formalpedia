-- Prove2me | Theorems.hex_52.hex_8f.Thm_FoundationsML_MultiClass_constrained_comparison_minimizer_order_preserving
-- name    : FoundationsML.MultiClass.constrained_comparison_minimizer_order_preserving
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:34:24.028621+00:00
-- url     : https://prove2.me/theorems/528f237b-a7a2-4b4b-9c0e-1eb13dfaed5c
-- title:
--   Constrained comparison (sum-to-zero) risk minimizers are order preserving: $q_i<q_j\Rightarrow f_i\le f_j$, strictly for convex differentiable $\varphi$ (Zhang, Thm 7)
-- statement:
--   This is Theorem 7 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.2): minimizers of the constrained comparison risk preserve the order of the class probabilities. The constrained comparison method, Eq. (12), is the extension of binary large-margin classification behind the multi-category SVM of Lee, Lin and Wahba (2004). It penalizes $\varphi(-f_k)$ for every wrong label $k$ and imposes the sum-to-zero constraint $\sum_kf_k=0$.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ be strictly decreasing. For class weights $q\in\mathbb R^K$ (in Zhang's setting, conditional class probabilities) and scores $f$ in
--   $$
--   \Omega=\Big\{f\in\mathbb R^K:\ \sum_kf_k=0\Big\},
--   $$
--   the conditional risk, Eq. (13), is
--   $$
--   W(q,f)=\sum_{c=1}^K(1-q_c)\,\varphi(-f_c).
--   $$
--
--   **Statement.** Let $f\in\Omega$ minimize $W(q,\cdot)$ over $\Omega$, and let $q_i<q_j$. Then:
--
--   1. $f_i\le f_j$;
--   2. if, moreover, $\varphi$ is convex and differentiable, then $f_i<f_j$.
--
--   So at an optimum, a more likely label never receives a smaller score, and for smooth convex losses it receives a strictly larger one. The plug-in rule $\arg\max_kf_k$ then selects a Bayes label. This order-preserving property underlies Zhang's consistency result for the method (his Theorem 8).
--
--   **Formalization Note.** Zhang assumes $\varphi$ strictly convex in part 2. Convexity suffices together with strict monotonicity, so the hypothesis here is weaker. Minimality is over all $g\in\mathbb R^K$ with $\sum_kg_k=0$, and no sign condition on $q$ is needed. Labels are `Fin K`.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.2, Eqs. (12)-(13) and Theorem 7 (phi strictly decreasing; strict part for differentiable convex phi, Zhang assumes strictly convex)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem constrained_comparison_minimizer_order_preserving {K : ℕ} (φ : ℝ → ℝ) (hφ : StrictAnti φ) (q f : Fin K → ℝ)
    (hf0 : ∑ k, f k = 0)
    (hmin : ∀ g : Fin K → ℝ, ∑ k, g k = 0 →
      ∑ c, (1 - q c) * φ (-f c) ≤ ∑ c, (1 - q c) * φ (-g c))
    (i j : Fin K) (hij : q i < q j) :
    f i ≤ f j ∧ (ConvexOn ℝ Set.univ φ → Differentiable ℝ φ → f i < f j) := by sorry

end FoundationsML.MultiClass

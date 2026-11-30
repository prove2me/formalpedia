-- Prove2me | Theorems.hex_4c.hex_c9.Thm_FoundationsML_MultiClass_one_vs_all_convex_isc
-- name    : FoundationsML.MultiClass.one_vs_all_convex_isc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:43:29.514485+00:00
-- url     : https://prove2.me/theorems/4cc9957e-e46e-5dee-8f22-e37b259ab9c4
-- title:
--   One-vs-all with differentiable convex $\varphi$, $\varphi'(0)<0$, is infinite-sample consistent (Zhang, Theorem 10)
-- statement:
--   This is Theorem 10 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1236), with the hypothesis $\varphi'(0)<0$ stated explicitly. It says that the one-vs-all method is infinite-sample consistent for every differentiable convex loss.
--
--   **Setting.** Let $\varphi:\mathbb R\to\mathbb R$ be convex, differentiable and bounded below, with $\varphi'(0)<0$. For conditional class probabilities $q\in\Lambda_K$ ($q_c\ge0$, $\sum_cq_c=1$), the conditional risk of the one-vs-all method (14) is, Eq. (15),
--   $$
--   W(q,f)=\sum_{c=1}^K\big[q_c\varphi(f_c)+(1-q_c)\varphi(-f_c)\big],\qquad f\in\mathbb R^K .
--   $$
--
--   **Statement.** If $q_i<q_j$ for some $j$, there is $\delta>0$ such that for every $f\in\mathbb R^K$ with $f_i=\max_kf_k$ there is $g\in\mathbb R^K$ with
--   $$
--   W(q,g)+\delta\le W(q,f).
--   $$
--   Equivalently,
--   $$
--   \inf\{W(q,f):\ f_i=\textstyle\sup_kf_k\}\ \ge\ W^\ast(q)+\delta\ >\ W^\ast(q),
--   $$
--   which is infinite-sample consistency on $\Omega=\mathbb R^K$ with respect to the $0$–$1$ loss (9).
--
--   **Remark on hypotheses.** Zhang states the theorem under the assumptions of Theorem 9 (convex, bounded below, differentiable, and $\varphi(z)<\varphi(-z)$ for $z>0$), and claims that they imply $\varphi'(0)<0$. That claim is false: $\varphi(z)=e^{-z}+z$ satisfies those assumptions, has $\varphi'(0)=0$, and the method is not consistent for it. With $\varphi'(0)<0$ assumed instead, the symmetry condition is unnecessary.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1236, Theorem 10 (hypothesis phi'(0)<0 made explicit)

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem one_vs_all_convex_isc {K : ℕ} (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : Differentiable ℝ φ) (hbdd : BddBelow (Set.range φ)) (hd0 : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1)
    (i j : Fin K) (hij : q i < q j) :
    ∃ δ > 0, ∀ f : Fin K → ℝ, (∀ k, f k ≤ f i) → ∃ g : Fin K → ℝ,
      ∑ c, (q c * φ (g c) + (1 - q c) * φ (-g c)) + δ ≤
        ∑ c, (q c * φ (f c) + (1 - q c) * φ (-f c)) := by sorry

end FoundationsML.MultiClass

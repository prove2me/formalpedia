-- Prove2me | Theorems.hex_48.hex_d5.Thm_FoundationsML_MultiClass_one_vs_all_minimizer_order_preserving_corrected
-- name    : FoundationsML.MultiClass.one_vs_all_minimizer_order_preserving_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:37:49.06713+00:00
-- url     : https://prove2.me/theorems/48d59afe-9025-53ab-acd8-441df564849d
-- title:
--   One-vs-all risk minimizers are order preserving given $\varphi'(0)<0$: corrected Zhang Thm 9
-- statement:
--   This is a corrected form of Theorem 9 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3): minimizers of the one-versus-all risk preserve the order of the class probabilities. Zhang's statement omits the hypothesis $\varphi'(0)<0$. His proof asserts that it follows from the other assumptions, but $\varphi(x)=e^{-x}+x$ shows that it does not (see the companion counterexample theorem). With the hypothesis added, the theorem holds.
--
--   **Setting.** The one-versus-all method, Eq. (14), trains each class against all the others with a binary margin loss $\varphi$. For a probability vector $q\in\Lambda_K$ ($q_c\ge0$, $\sum_cq_c=1$) and scores $f\in\mathbb R^K$, the conditional risk is, Eq. (15),
--   $$
--   W(q,f)=\sum_{c=1}^K\big[q_c\,\varphi(f_c)+(1-q_c)\,\varphi(-f_c)\big].
--   $$
--
--   **Statement.** Let $\varphi:\mathbb R\to\mathbb R$ satisfy:
--
--   1. $\varphi$ is convex and differentiable;
--   2. $\varphi(z)<\varphi(-z)$ for every $z>0$;
--   3. $\varphi'(0)<0$.
--
--   If $f$ minimizes $W(q,\cdot)$ over $\mathbb R^K$ and $q_i<q_j$, then $f_i<f_j$.
--
--   Hence the plug-in rule $\arg\max_kf_k$ applied to an optimal one-versus-all score vector always returns a Bayes label. This order-preserving property is the basis of the infinite-sample consistency of the one-versus-all method (Zhang's Theorem 10) for losses such as the logistic loss $\ln(1+e^{-v})$, the exponential loss $e^{-v}$, and the least-squares loss $(1-v)^2$.
--
--   **Formalization Note.** Zhang also allows extended-real scores and assumes $\varphi$ bounded below. Both matter only for minimizers at infinity. Here scores are real, so lower boundedness is not needed.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.3, Eqs. (14)-(15), Theorem 9 and its proof, with the hypothesis phi'(0) < 0 (claimed but not implied in the proof) added explicitly

import Mathlib

namespace FoundationsML.MultiClass

open Finset

theorem one_vs_all_minimizer_order_preserving_corrected {K : ℕ} (φ : ℝ → ℝ) (hconv : ConvexOn ℝ Set.univ φ)
    (hdiff : Differentiable ℝ φ) (hsym : ∀ z : ℝ, 0 < z → φ z < φ (-z))
    (hd0 : deriv φ 0 < 0)
    (q : Fin K → ℝ) (hq0 : ∀ c, 0 ≤ q c) (hq1 : ∑ c, q c = 1) (f : Fin K → ℝ)
    (hf : ∀ g : Fin K → ℝ, ∑ c, (q c * φ (f c) + (1 - q c) * φ (-f c)) ≤
      ∑ c, (q c * φ (g c) + (1 - q c) * φ (-g c)))
    (i j : Fin K) (hij : q i < q j) : f i < f j := by sorry

end FoundationsML.MultiClass

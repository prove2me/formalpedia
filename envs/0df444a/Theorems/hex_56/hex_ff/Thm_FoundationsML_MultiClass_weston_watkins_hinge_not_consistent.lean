-- Prove2me | Theorems.hex_56.hex_ff.Thm_FoundationsML_MultiClass_weston_watkins_hinge_not_consistent
-- name    : FoundationsML.MultiClass.weston_watkins_hinge_not_consistent
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:16:39.126141+00:00
-- url     : https://prove2.me/theorems/56ff0c31-c08f-58fd-abd1-92e9eb29e4f3
-- title:
--   Weston–Watkins pairwise hinge loss is not infinite-sample consistent: $W^\ast(q)=W(q,(1,1,0))=1+q_1+q_2+4q_3$ (Zhang, Prop. 29)
-- statement:
--   This is Proposition 29 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Appendix C). It shows that the pairwise-comparison method with the SVM hinge loss, which is the multi-class SVM of Weston and Watkins cited in the chapter notes of Mohri, Rostamizadeh and Talwalkar, Chapter 9, is not infinite-sample consistent. The theorem adds an explicit family of strict near-minimizers that predict a non-Bayes label.
--
--   **Setting.** There are three classes with conditional probabilities $q=(q_1,q_2,q_3)$ satisfying
--   $$
--   0<q_3<q_2<q_1,\qquad q_1<q_2+q_3,\qquad q_2>2q_3,\qquad q_1+q_2+q_3=1 .
--   $$
--   For example, $q=(0.45,0.4,0.15)$. Let $\varphi(z)=(1-z)_+=\max\{0,1-z\}$ be the hinge loss. The conditional risk of scores $f=(f_1,f_2,f_3)$ under Zhang's Eq. (10) is
--   $$
--   W(q,f)=\sum_{c=1}^3q_c\sum_{k=1}^3\varphi(f_c-f_k).
--   $$
--
--   **Statement.**
--
--   1. $W(q,f)\ge1+q_1+q_2+4q_3$ for every $f\in\mathbb R^3$.
--   2. $W(q,(1,1,0))=1+q_1+q_2+4q_3$. So the minimum $W^\ast(q)$ is attained at scores that tie the Bayes label $1$ with label $2$.
--   3. For every $0<\eta\le1$, the scores $f=(1,1+\eta,0)$ predict label $2$ strictly, and
--   $$W(q,f)\le W^\ast(q)+\eta .$$
--
--   Hence $\inf\{W(q,f):f_2>f_1\}=W^\ast(q)$ although $q_2<q_1$. Minimizing the Weston–Watkins hinge risk does not force the Bayes prediction, so the method is not infinite-sample consistent. This contrasts with the differentiable case of Zhang's Theorem 6 (for instance the exponential loss of $F_{\mathrm{sum}}$).
--
--   **Formalization Note.** The sum over $k$ includes $k=c$, as in Zhang's Eq. (10); it contributes the constant $\varphi(0)=1$. Zhang's hypothesis $q_3<q_2$ is kept although it follows from $q_2>2q_3>q_3$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Appendix C, Proposition 29 (pairwise comparison method Eq. (10) with phi(z)=(1-z)_+, K=3); the Weston-Watkins multi-class SVM is cited in Mohri-Rostamizadeh-Talwalkar, Foundations of Machine Learning (2nd ed.), Section 9.6 chapter notes

import Mathlib

namespace FoundationsML.MultiClass

theorem weston_watkins_hinge_not_consistent (q₁ q₂ q₃ : ℝ) (h3 : 0 < q₃) (h32 : q₃ < q₂) (h21 : q₂ < q₁)
    (h1 : q₁ < q₂ + q₃) (h2 : 2 * q₃ < q₂) (hsum : q₁ + q₂ + q₃ = 1) :
    let φ : ℝ → ℝ := fun z => max 0 (1 - z)
    let W : ℝ → ℝ → ℝ → ℝ := fun f₁ f₂ f₃ =>
      q₁ * (φ (f₁ - f₁) + φ (f₁ - f₂) + φ (f₁ - f₃)) +
      q₂ * (φ (f₂ - f₁) + φ (f₂ - f₂) + φ (f₂ - f₃)) +
      q₃ * (φ (f₃ - f₁) + φ (f₃ - f₂) + φ (f₃ - f₃))
    (∀ f₁ f₂ f₃, 1 + q₁ + q₂ + 4 * q₃ ≤ W f₁ f₂ f₃) ∧
    W 1 1 0 = 1 + q₁ + q₂ + 4 * q₃ ∧
    (∀ η, 0 < η → η ≤ 1 →
      (1 : ℝ) < 1 + η ∧ W 1 (1 + η) 0 ≤ 1 + q₁ + q₂ + 4 * q₃ + η) := by sorry

end FoundationsML.MultiClass

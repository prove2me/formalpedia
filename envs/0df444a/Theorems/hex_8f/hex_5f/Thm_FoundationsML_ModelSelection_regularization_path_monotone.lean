-- Prove2me | Theorems.hex_8f.hex_5f.Thm_FoundationsML_ModelSelection_regularization_path_monotone
-- name    : FoundationsML.ModelSelection.regularization_path_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:56:32.897678+00:00
-- url     : https://prove2.me/theorems/8f5fdf0c-4af2-4752-8329-15017dd9ee96
-- title:
--   Regularization path: $\lambda_1<\lambda_2\Rightarrow\mathcal R(h_{\lambda_2})\le\mathcal R(h_{\lambda_1}),\ \widehat R_S(h_{\lambda_1})\le\widehat R_S(h_{\lambda_2})$
-- statement:
--   Larger regularization parameters select less complex hypotheses (Section 4.6).
--
--   Let $H$ be a hypothesis set, $\widehat R_S:H\to\mathbb R$ the empirical error on a sample $S$, and $\mathcal R:H\to\mathbb R$ a regularization term. Let $0\le\lambda_1<\lambda_2$, and let $h_1,h_2\in H$ be solutions of the regularized problems
--   $$h_1\in\operatorname*{argmin}_{h\in H}\ \widehat R_S(h)+\lambda_1\mathcal R(h),\qquad h_2\in\operatorname*{argmin}_{h\in H}\ \widehat R_S(h)+\lambda_2\mathcal R(h).$$
--   Then
--   $$\mathcal R(h_2)\le\mathcal R(h_1)\qquad\text{and}\qquad\widehat R_S(h_1)\le\widehat R_S(h_2).$$
--
--   This makes precise the remark in Section 4.6 that "larger values of $\lambda$ further penalize more complex hypotheses, while, for $\lambda$ close or equal to zero, the regularization term has no effect and the algorithm coincides with ERM". Increasing $\lambda$ trades empirical error for a smaller complexity $\mathcal R(h)$, the trade-off that $\lambda$ is selected to balance, typically by ($n$-fold) cross-validation. Taking $\lambda_1=0$ shows that the ERM solution has the smallest empirical error and the largest complexity along the regularization path.
--
--   **Formalization Note.** $H$ is an arbitrary type, and $\widehat R_S$ and $\mathcal R$ are arbitrary real-valued functions on it, so the statement applies to any regularizer, e.g. $\mathcal R(h)=\|h\|^p$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.6 (Regularization-based algorithms), p. 73 ('Larger values of lambda further penalize more complex hypotheses, while, for lambda close or equal to zero, the regularization term has no effect and the algorithm coincides with ERM')

import Mathlib

namespace FoundationsML.ModelSelection

/-- Effect of the regularization parameter (Mohri, Rostamizadeh & Talwalkar, *Foundations of
Machine Learning*, 2nd ed., 2018, Section 4.6, p. 73): if `h₁` minimizes `R̂_S(h) + λ₁ R(h)` and
`h₂` minimizes `R̂_S(h) + λ₂ R(h)` with `0 ≤ λ₁ < λ₂`, then `R(h₂) ≤ R(h₁)` (larger `λ`
penalizes complex hypotheses more) and `R̂_S(h₁) ≤ R̂_S(h₂)`. -/
theorem regularization_path_monotone {H : Type*} (Remp Rreg : H → ℝ) (lam₁ lam₂ : ℝ) (h0 : 0 ≤ lam₁)
    (hlam : lam₁ < lam₂) (h₁ h₂ : H)
    (hmin₁ : ∀ h, Remp h₁ + lam₁ * Rreg h₁ ≤ Remp h + lam₁ * Rreg h)
    (hmin₂ : ∀ h, Remp h₂ + lam₂ * Rreg h₂ ≤ Remp h + lam₂ * Rreg h) :
    Rreg h₂ ≤ Rreg h₁ ∧ Remp h₁ ≤ Remp h₂ := by sorry

end FoundationsML.ModelSelection

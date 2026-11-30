-- Prove2me | Theorems.hex_99.hex_63.Thm_FoundationsML_MultiClass_one_vs_all_least_squares_low_noise_rate
-- name    : FoundationsML.MultiClass.one_vs_all_least_squares_low_noise_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:29:20.953637+00:00
-- url     : https://prove2.me/theorems/99638699-b31e-581c-a04d-645892502c1b
-- title:
--   Low-noise rate for least-squares one-vs-all: $\ell(T f)-\ell_B\le(\Delta R/2)^{(\alpha+1)/(\alpha+2)}c_\gamma^{1/(\alpha+2)}$ (Zhang, Theorem 13)
-- statement:
--   This is Theorem 13 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3, p. 1237), instantiated for the least-squares one-vs-all method. It improves the square-root rate of the excess $0$–$1$ risk when the conditional class probabilities are well separated.
--
--   **Setting.** Let $\mu$ be a probability distribution of $X$, with conditional class probabilities $\eta_c(x)=P(Y=c\mid X=x)$ for $c=1,\dots,K$, so $\eta_c\ge0$ and $\sum_c\eta_c=1$. A score function $f:\mathcal X\to\mathbb R^K$ is trained with the one-vs-all least-squares loss
--   $$
--   \Psi_y(f)=(1-f_y)^2+\sum_{c\neq y}(1+f_c)^2 .
--   $$
--   Write $T(x)$ for a measurable selection of a class maximizing $f(x)$, and let:
--
--   1. $\Delta W(x)=\sum_c\big(f_c(x)-(2\eta_c(x)-1)\big)^2$ be the pointwise excess surrogate risk;
--   2. $e(x)=\max_c\eta_c(x)-\eta_{T(x)}(x)$ be the pointwise excess classification error, so $\int e\,d\mu=\ell(T(f))-\ell_B$.
--
--   **Margin condition.** Let $\gamma:\mathcal X\to(0,1]$ be measurable and bound the margin from below: $\gamma(x)\le\max_k\eta_k(x)-\eta_c(x)$ whenever $\eta_c(x)<\max_k\eta_k(x)$. Zhang's margin, the gap between the largest and the second-largest conditional probability (set to $1$ when all are equal), is such a function. Fix $\alpha\ge0$ with $c_\gamma=\mathbb E_X\,\gamma(X)^{-\alpha}<\infty$.
--
--   **Statement.** If $\Delta W$ is integrable, then
--   $$
--   \ell(T(f))-\ell_B=\int e\,d\mu\ \le\ \Big(\frac12\int\Delta W\,d\mu\Big)^{\frac{\alpha+1}{\alpha+2}}\,c_\gamma^{\frac1{\alpha+2}} .
--   $$
--
--   This is Zhang's bound $c_\varphi^{(2\alpha+2)/(\alpha+2)}(\Delta R)^{(\alpha+1)/(\alpha+2)}c_\gamma^{1/(\alpha+2)}$ with $c_\varphi^2=\frac12$, the constant of the least-squares one-vs-all method. For $\alpha=0$ it reduces to the square-root bound $\int e\le\sqrt{\frac12\int\Delta W}$. As $\alpha\to\infty$ the exponent tends to $1$, which is a linear rate.
--
--   **Formalization Note.** The margin enters through any measurable lower bound $\gamma\in(0,1]$ of the margin, which includes Zhang's $\gamma$. The excess surrogate risk is expressed through its pointwise form $\Delta W$.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, p. 1237, Theorem 13 (with Theorem 11 / Remark 12 constant c_phi^2 = 1/2 for least-squares one-vs-all, Section 4.3)

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory Finset

theorem one_vs_all_least_squares_low_noise_rate {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {K : ℕ} (hK : 0 < K) (η : X → Fin K → ℝ) (hη0 : ∀ x c, 0 ≤ η x c)
    (hη1 : ∀ x, ∑ c, η x c = 1) (hηm : ∀ c, Measurable fun x => η x c)
    (f : X → Fin K → ℝ)
    (T : X → Fin K) (hTm : Measurable T) (hT : ∀ x c, f x c ≤ f x (T x))
    (γ : X → ℝ) (hγm : Measurable γ) (hγ0 : ∀ x, 0 < γ x) (hγ1 : ∀ x, γ x ≤ 1)
    (hγ : ∀ x c, η x c < univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) →
      γ x ≤ univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x c)
    (α : ℝ) (hα : 0 ≤ α) (hγi : Integrable (fun x => γ x ^ (-α)) μ)
    (hΔi : Integrable (fun x => ∑ c, (f x c - (2 * η x c - 1)) ^ 2) μ) :
    let ΔW : X → ℝ := fun x => ∑ c, (f x c - (2 * η x c - 1)) ^ 2
    let e : X → ℝ := fun x =>
      univ.sup' (univ_nonempty_iff.2 ⟨⟨0, hK⟩⟩) (η x) - η x (T x)
    let cγ : ℝ := ∫ x, γ x ^ (-α) ∂μ
    ∫ x, e x ∂μ ≤ ((∫ x, ΔW x ∂μ) / 2) ^ ((α + 1) / (α + 2)) * cγ ^ (1 / (α + 2)) := by sorry

end FoundationsML.MultiClass

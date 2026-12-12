-- Prove2me | Theorems.hex_bb.hex_14.Thm_SqueezeSense_lemma_5
-- name    : SqueezeSense.lemma_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:49.076004+00:00
-- url     : https://prove2.me/theorems/bb14940e-bcc1-5390-be21-d4b3023bfdd1
-- title:
--   Lemma 5 — convolution of Gaussian distributions
-- statement:
--   Let $V_1,V_2\in\mathbb R^{n\times n}$ be positive semidefinite and $m_1,m_2\in\mathbb R^n$. Then
--   $$\mathcal N[m_1,V_1]*\mathcal N[m_2,V_2]=\mathcal N[m_1+m_2,V_1+V_2]\qquad\text{(C5)},$$
--   and, equivalently, if $r_1\sim\mathcal N[m_1,V_1]$ and $r_2\sim\mathcal N[m_2,V_2]$ are independent then $r_1+r_2\sim\mathcal N[m_1+m_2,V_1+V_2]$ (C7).
--
--   This closure property is used in Lemmas 6 and 8.
--
--   Differences from the source:
--   - reading: N[m, V] is the density (C4), which requires V positive definite, while V₁, V₂ are only positive semidefinite → N[m, V] is the Gaussian measure on ℝⁿ with mean m and covariance V (Mathlib multivariateGaussian), convolution of measures; reason: the density form exists only for V ≻ 0; the measure form agrees with it there and gives the lemma its stated PSD scope
-- source:
--   arXiv:2609.38678v1, Lemma 5, p. 27

import Mathlib

open MeasureTheory ProbabilityTheory

namespace SqueezeSense

/-- Lemma 5 (C5), (C7): for positive semidefinite `V₁, V₂` and means `m₁, m₂ ∈ ℝⁿ`,
`N[m₁, V₁] ∗ N[m₂, V₂] = N[m₁ + m₂, V₁ + V₂]`; equivalently, the sum of independent
`r₁ ∼ N[m₁, V₁]` and `r₂ ∼ N[m₂, V₂]` has law `N[m₁ + m₂, V₁ + V₂]`. -/
theorem lemma_5 {n : ℕ} (m₁ m₂ : EuclideanSpace ℝ (Fin n)) (V₁ V₂ : Matrix (Fin n) (Fin n) ℝ)
    (h₁ : V₁.PosSemidef) (h₂ : V₂.PosSemidef) :
    (multivariateGaussian m₁ V₁).conv (multivariateGaussian m₂ V₂) =
        multivariateGaussian (m₁ + m₂) (V₁ + V₂) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (r₁ r₂ : Ω → EuclideanSpace ℝ (Fin n)), Measurable r₁ → Measurable r₂ →
        IndepFun r₁ r₂ P → P.map r₁ = multivariateGaussian m₁ V₁ →
        P.map r₂ = multivariateGaussian m₂ V₂ →
        P.map (fun ω => r₁ ω + r₂ ω) = multivariateGaussian (m₁ + m₂) (V₁ + V₂) := by sorry

end SqueezeSense

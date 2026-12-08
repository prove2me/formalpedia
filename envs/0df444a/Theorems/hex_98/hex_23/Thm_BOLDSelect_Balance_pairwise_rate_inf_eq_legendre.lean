-- Prove2me | Theorems.hex_98.hex_23.Thm_BOLDSelect_Balance_pairwise_rate_inf_eq_legendre
-- name    : BOLDSelect.Balance.pairwise_rate_inf_eq_legendre
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:08:09.346489+00:00
-- url     : https://prove2.me/theorems/9823c7c4-ae14-5c53-8716-dfee9015ea85
-- title:
--   (3) = (4): the pairwise infimum between the means equals the Legendre value at the balanced tilt
-- statement:
--   **Equality of the pairwise rate expressions (3) and (4): the infimum over the interval between the means equals the Gärtner–Ellis value at the balanced tilt.**
--
--   Let $F_1,F_2$ be probability measures on $\mathbb R$ that are not point masses, with means $\mu_1$ and $\mu_2$. Assume their cumulant generating functions $\Lambda_i(l)=\log\int e^{lw}F_i(dw)$ are finite in a neighbourhood of $l=0$. Write $I_i(v)=\sup_l(lv-\Lambda_i(l))$ for the Cramér rate functions. Let $l_1,l_2$ be interior points of the domains of $\Lambda_1$ and $\Lambda_2$ whose tilted means coincide,
--   $$\Lambda_1'(l_1)=\Lambda_2'(l_2)=u,$$
--   and let $\alpha_1>0$, $\alpha_2\ge0$ satisfy the balance condition (9), $\alpha_1l_1+\alpha_2l_2=0$, with $l_2\ge0$. Then $\mu_2\le u\le\mu_1$, and
--   $$\inf_{v\in[\mu_2,\mu_1]}\big[\alpha_1I_1(v)+\alpha_2I_2(v)\big]=\alpha_1\big(l_1u-\Lambda_1(l_1)\big)+\alpha_2\big(l_2u-\Lambda_2(l_2)\big).$$
--
--   In the paper (Section 2, p. 3370) the pairwise rate $\Gamma_x(\alpha)$ appears in two forms:
--
--   - (3), obtained from the Gärtner–Ellis theorem as a value of a Legendre transform at the tilts;
--   - (4), an infimum over $u$ between the two means of $\alpha_{x^*}I_{x^*}(u)+\alpha_xI_x(u)$.
--
--   This theorem shows that the two coincide, with $F_1$ the best system and $F_2$ a competitor. It also shows that the minimizing $u$ is the common tilted mean satisfying (9), and that it lies between the two means.
--
--   **Formalization Note.** $I_i$ is `legendre (logMGF F id)` converted to $[0,\infty]$ by `toENNReal`. The weights enter as `ENNReal.ofReal α`. Non-degeneracy is stated as `F {c}ᶜ ≠ 0` for every $c$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: equations (3) (Gartner-Ellis form of the pairwise rate) and (4) (infimum over u between the means), and the first-order condition (9)

import Theorems.hex_16.hex_43.Thm_BOLDSelect_Balance_pairwise_rate_min_at_balanced_tilt
import Theorems.hex_a9.hex_27.Thm_BOLDSelect_Balance_cgf_deriv_strictMonoOn

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_rate_inf_eq_legendre (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁]
    [IsProbabilityMeasure F₂] (μ₁ μ₂ : ℝ) (hm₁ : ∫ t, t ∂F₁ = μ₁) (hm₂ : ∫ t, t ∂F₂ = μ₂)
    (h0₁ : (0 : ℝ) ∈ interior (integrableExpSet id F₁))
    (h0₂ : (0 : ℝ) ∈ interior (integrableExpSet id F₂))
    (hnd₁ : ∀ c : ℝ, F₁ {c}ᶜ ≠ 0) (hnd₂ : ∀ c : ℝ, F₂ {c}ᶜ ≠ 0) (l₁ l₂ u : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id F₁)) (hl₂ : l₂ ∈ interior (integrableExpSet id F₂))
    (hu₁ : deriv (cgf id F₁) l₁ = u) (hu₂ : deriv (cgf id F₂) l₂ = u)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 ≤ α₂) (hbal : α₁ * l₁ + α₂ * l₂ = 0) (hl₂0 : 0 ≤ l₂) :
    u ∈ Icc μ₂ μ₁ ∧
    (⨅ v ∈ Icc μ₂ μ₁, ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) v).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) v).toENNReal) =
      ENNReal.ofReal (α₁ * (l₁ * u - cgf id F₁ l₁) + α₂ * (l₂ * u - cgf id F₂ l₂)) := by sorry

end BOLDSelect.Balance

-- Prove2me | Theorems.hex_4e.hex_bc.Thm_BOLDSelect_Balance_pairwise_logMGF_factorization
-- name    : BOLDSelect.Balance.pairwise_logMGF_factorization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:09:43.454325+00:00
-- url     : https://prove2.me/theorems/4ebcdf71-8eb2-52eb-afe4-b099107905cd
-- title:
--   $\log E e^{\gamma_1\theta_x+\gamma_2\theta_y}=m_1\Psi_x(\gamma_1/m_1)+m_2\Psi_y(\gamma_2/m_2)$
-- statement:
--   **Cumulant factorization behind the Gärtner–Ellis derivation of (4).**
--
--   Let $(W_{x,k})_{x,k}$ be the observation array of the ranking-and-selection model. All $W_{x,k}$ are mutually independent, and $W_{x,k}$ has law $F_x$ for every $k$. For an alternative $x$ and a sample size $m$, let
--   $$\theta_x=\frac1m\sum_{k<m}W_{x,k}$$
--   be the sample mean of the first $m$ observations of $x$. Let
--   $$\Psi_x(\gamma)=\log\mathbb E\big(e^{\gamma W_x}\big)\in(-\infty,\infty]$$
--   be the log-moment generating function of $F_x$.
--
--   For two distinct alternatives $x\ne y$, sample sizes $m_1,m_2\in\mathbb N$ and real $\gamma_1,\gamma_2$, the following hold:
--
--   1. The joint log-MGF splits:
--   $$\log\mathbb E\big(e^{\gamma_1\theta_x+\gamma_2\theta_y}\big)=\log\mathbb E\big(e^{\gamma_1\theta_x}\big)+\log\mathbb E\big(e^{\gamma_2\theta_y}\big).$$
--   2. $\log\mathbb E\big(e^{\gamma_1\theta_x}\big)=m_1\,\Psi_x(\gamma_1/m_1)$.
--   3. $\log\mathbb E\big(e^{\gamma_2\theta_y}\big)=m_2\,\Psi_y(\gamma_2/m_2)$.
--
--   All identities hold in the extended reals, including the case of an infinite moment generating function.
--
--   This is the observation the paper uses (p. 3370) before applying the Gärtner–Ellis theorem to the pairwise comparison between $x^*$ and $x$. With $m_1=\alpha_{x^*}n$ and $m_2=\alpha_xn$, the scaled cumulant $\frac1n\log\mathbb E\,e^{n(\gamma_1\theta_{x^*}+\gamma_2\theta_x)}$ equals exactly $\alpha_{x^*}\Psi_{x^*}(\gamma_1/\alpha_{x^*})+\alpha_x\Psi_x(\gamma_2/\alpha_x)$. The Legendre transform of this function produces the rate (4).
--
--   **Formalization Note.** `logMGF P ζ l` is $\log\int e^{l\zeta}\,dP$, computed with a lower Lebesgue integral in $[0,\infty]$ and an extended-real logarithm, so no integrability hypothesis is needed. For $m=0$ the sample mean is $0$ by Lean's convention $a/0=0$, and both sides vanish.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370, displayed identity log E(e^{γ1 θ^n_{x*} + γ2 θ^n_x}) = log E(e^{γ1 θ^n_{x*}}) + log E(e^{γ2 θ^n_x}) preceding eq. (4), with Ψ_x(γ) = log E(e^{γ W_x}).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_logMGF_factorization {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (m₁ m₂ : ℕ) (γ₁ γ₂ : ℝ) :
    BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => γ₁ * ((∑ k ∈ Finset.range m₁, W x k ω) / m₁) +
          γ₂ * ((∑ k ∈ Finset.range m₂, W y k ω) / m₂)) 1 =
      BellWilliams2001.ThresholdPolicy.logMGF P
          (fun ω => (∑ k ∈ Finset.range m₁, W x k ω) / m₁) γ₁ +
        BellWilliams2001.ThresholdPolicy.logMGF P
          (fun ω => (∑ k ∈ Finset.range m₂, W y k ω) / m₂) γ₂ ∧
    BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => (∑ k ∈ Finset.range m₁, W x k ω) / m₁) γ₁ =
      (m₁ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F x) id (γ₁ / m₁) ∧
    BellWilliams2001.ThresholdPolicy.logMGF P
        (fun ω => (∑ k ∈ Finset.range m₂, W y k ω) / m₂) γ₂ =
      (m₂ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ₂ / m₂) := by sorry

end BOLDSelect.Balance

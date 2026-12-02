-- Prove2me | Theorems.hex_a4.hex_e9.Thm_BOLDSelect_Balance_pairwise_chernoff_bound
-- name    : BOLDSelect.Balance.pairwise_chernoff_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:21:10.595534+00:00
-- url     : https://prove2.me/theorems/a4e922fd-6526-5b84-8e5a-7865ea8b9f96
-- title:
--   Chernoff bound: $\log P(\theta_x\le\theta_y)\le m_1\Psi_x(-\gamma/m_1)+m_2\Psi_y(\gamma/m_2)$
-- statement:
--   **Chernoff bound for the pairwise comparison (upper half of (3)–(4)).**
--
--   Let $(W_{z,k})$ be the observation array: mutually independent, with $W_{z,k}\sim F_z$. Fix two distinct alternatives $x\ne y$ and sample sizes $m_1,m_2$. Let
--   $$\theta_x=\frac1{m_1}\sum_{k<m_1}W_{x,k},\qquad \theta_y=\frac1{m_2}\sum_{k<m_2}W_{y,k}$$
--   be the sample means, and let $\Psi_z(\gamma)=\log\mathbb E\,e^{\gamma W_z}\in(-\infty,\infty]$. Then for every $\gamma\ge0$,
--   $$P(\theta_x\le\theta_y)\le\Big(\mathbb E\,e^{-\frac{\gamma}{m_1}W_x}\Big)^{m_1}\Big(\mathbb E\,e^{\frac{\gamma}{m_2}W_y}\Big)^{m_2},$$
--   and equivalently
--   $$\log P(\theta_x\le\theta_y)\le m_1\Psi_x\!\left(-\frac{\gamma}{m_1}\right)+m_2\Psi_y\!\left(\frac{\gamma}{m_2}\right).$$
--
--   Take $x=x^*$, $m_1=\alpha_{x^*}n$ and $m_2=\alpha_xn$, and replace $\gamma$ by $n\gamma$. This gives the non-asymptotic bound
--   $$-\frac1n\log P(\theta^n_{x^*}\le\theta^n_x)\ge-\alpha_{x^*}\Psi_{x^*}(-\gamma/\alpha_{x^*})-\alpha_x\Psi_x(\gamma/\alpha_x)\qquad(\gamma\ge0).$$
--   This is the exponential Chebyshev (Chernoff) inequality underlying the upper bound in the Gärtner–Ellis derivation of the pairwise rate $\Gamma_x$ in (3)–(4). Its right side is the scaled cumulant $\Lambda$ of `pairwise_cumulant_legendre`, evaluated at $(-\gamma,\gamma)$.
--
--   **Formalization Note.** Expectations of $e^{(\cdot)}$ are lower Lebesgue integrals in $[0,\infty]$, and logarithms are extended reals, so the bound holds without moment assumptions; it is trivial when a moment generating function is infinite.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370, eqs. (3)-(4): upper-bound half of the Gärtner–Ellis derivation of the pairwise rate Γ_x = −lim (1/n) log P(θ^n_{x*} < θ^n_x), via the cumulant splitting log E(e^{γ1 θ_{x*}+γ2 θ_x}) = log E(e^{γ1 θ_{x*}}) + log E(e^{γ2 θ_x}).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_chernoff_bound {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (m₁ m₂ : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) :
    P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤ (∑ k ∈ Finset.range m₂, W y k ω) / m₂} ≤
        (∫⁻ w, ENNReal.ofReal (Real.exp (-γ / m₁ * w)) ∂(F x)) ^ m₁ *
          (∫⁻ w, ENNReal.ofReal (Real.exp (γ / m₂ * w)) ∂(F y)) ^ m₂ ∧
      ENNReal.log (P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤
          (∑ k ∈ Finset.range m₂, W y k ω) / m₂}) ≤
        (m₁ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F x) id (-γ / m₁) +
          (m₂ : EReal) * BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ / m₂) := by sorry

end BOLDSelect.Balance

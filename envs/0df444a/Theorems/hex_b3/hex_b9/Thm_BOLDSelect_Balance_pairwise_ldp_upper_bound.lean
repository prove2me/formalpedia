-- Prove2me | Theorems.hex_b3.hex_b9.Thm_BOLDSelect_Balance_pairwise_ldp_upper_bound
-- name    : BOLDSelect.Balance.pairwise_ldp_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:37:23.308175+00:00
-- url     : https://prove2.me/theorems/b3b9f927-0fd2-529b-a535-526f6558f3ed
-- title:
--   LDP upper bound: $\limsup\frac1n\log P(\theta_x^n\le\theta_y^n)\le\alpha_1\Psi_x(-\gamma/\alpha_1)+\alpha_2\Psi_y(\gamma/\alpha_2)$
-- statement:
--   **Large-deviations upper bound for the pairwise comparison under an allocation $N^n/n\to\alpha$.**
--
--   Let $(W_{z,k})$ be the observation array: mutually independent, with $W_{z,k}\sim F_z$ a probability law. Fix two alternatives $x\ne y$. Suppose that after $n$ stages they have received $m_1(n)$ and $m_2(n)$ samples, with $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$. Let $\theta^n_x$ and $\theta^n_y$ be the corresponding sample means, and let $\Psi_z(\gamma)=\log\mathbb E\,e^{\gamma W_z}$.
--
--   Let $\gamma\ge0$ be such that $-\gamma/\alpha_1$ lies in the interior of the domain of the moment generating function of $F_x$, and $\gamma/\alpha_2$ in that of $F_y$. Then for every $\varepsilon>0$ and all sufficiently large $n$,
--   $$P\big(\theta^n_x\le\theta^n_y\big)\le\exp\Big(n\big(\alpha_1\Psi_x(-\gamma/\alpha_1)+\alpha_2\Psi_y(\gamma/\alpha_2)+\varepsilon\big)\Big).$$
--   Equivalently,
--   $$\limsup_{n\to\infty}\frac1n\log P(\theta^n_x\le\theta^n_y)\le\alpha_1\Psi_x(-\gamma/\alpha_1)+\alpha_2\Psi_y(\gamma/\alpha_2).$$
--
--   With $x=x^*$ and $y$ a suboptimal alternative, optimizing over $\gamma\ge0$ gives the upper-bound half of
--   $$\Gamma_x(\alpha_{x^*},\alpha_x;\mu)=-\lim_n\frac1n\log P(\theta^n_{x^*}<\theta^n_x)$$
--   in (3). This holds for an allocation with $N^n_x/n\to\alpha_x$, not only for $N^n_x=\alpha_xn$, which settles the "minor technical nuisances" mentioned before (3). The right side is the scaled cumulant $\Lambda(-\gamma,\gamma)$ of `pairwise_cumulant_legendre`, and its Legendre dual is the expression (4).
--
--   **Formalization Note.** The probability is in $[0,\infty]$, and $\Psi$ is the platform's extended-real `logMGF`, which is real here by the domain hypotheses. `integrableExpSet` is Mathlib's domain of the moment generating function.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370, eqs. (3)-(4): Γ_x(α_{x*}, α_x; μ) = −lim (1/n) log P(θ^n_{x*} < θ^n_x), derived with the Gärtner–Ellis theorem from the cumulant splitting; remark before (3) on allocations with N^n_x/n → α_x

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pairwise_ldp_upper_bound {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (hF : ∀ x, IsProbabilityMeasure (F x))
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n : ℕ => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n : ℕ => (m₂ n : ℝ) / n) atTop (𝓝 α₂))
    (γ : ℝ) (hγ : 0 ≤ γ) (hγ₁ : -γ / α₁ ∈ interior (integrableExpSet id (F x)))
    (hγ₂ : γ / α₂ ∈ interior (integrableExpSet id (F y))) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / m₁ n ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / m₂ n} ≤
        ENNReal.ofReal (Real.exp (n * (α₁ *
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id (-γ / α₁)).toReal +
          α₂ * (BellWilliams2001.ThresholdPolicy.logMGF (F y) id (γ / α₂)).toReal + ε))) := by sorry

end BOLDSelect.Balance

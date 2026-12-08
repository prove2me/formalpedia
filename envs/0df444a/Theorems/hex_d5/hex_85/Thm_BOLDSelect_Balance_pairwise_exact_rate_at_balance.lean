-- Prove2me | Theorems.hex_d5.hex_85.Thm_BOLDSelect_Balance_pairwise_exact_rate_at_balance
-- name    : BOLDSelect.Balance.pairwise_exact_rate_at_balance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T12:58:57.87977+00:00
-- url     : https://prove2.me/theorems/d585ce85-e716-57ac-8ea7-6a96a9dc79c3
-- title:
--   Exact pairwise rate at the balance point (9): $\frac1n\log P(\theta^n_x\le\theta^n_y)\to\alpha_1\Psi_x(l_1)+\alpha_2\Psi_y(l_2)$
-- statement:
--   **Exact large-deviations rate of a pairwise comparison at the balance point (9): the identity between (3) and (4).**
--
--   Consider the sampling model of the paper: observations $W_{x,k}$ are mutually independent and $W_{x,k}$ has law $F_x$. Let $x\neq y$ be two systems with sample counts satisfying $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$. Let $\Psi_x$ and $\Psi_y$ be their cumulant generating functions, and assume that $\Psi_x'$ and $\Psi_y'$ are strictly increasing on the interiors of their domains, i.e. the laws are non-degenerate. Suppose $l_1,l_2$ are interior points with $l_2\ge0$ such that
--
--   1. the tilted means agree: $\Psi_x'(l_1)=\Psi_y'(l_2)=:u^*$;
--   2. the tilts balance: $\alpha_1l_1+\alpha_2l_2=0$.
--
--   These are the first-order conditions (9), $\alpha_1D_x(u^*)+\alpha_2D_y(u^*)=0$, for the minimizer $u^*$ of (4), because the derivative of the rate function at a tilted mean is the tilt. Then for every $\eta>0$, for all sufficiently large $n$,
--   $$e^{\,n(K-\eta)}\ \le\ P\big(\theta^n_x\le\theta^n_y\big)\ \le\ e^{\,n(K+\eta)},\qquad K=\alpha_1\Psi_x(l_1)+\alpha_2\Psi_y(l_2).$$
--   Consequently,
--   $$\lim_{n\to\infty}\frac1n\log P(\theta^n_x\le\theta^n_y)=-\big(\alpha_1I_x(u^*)+\alpha_2I_y(u^*)\big),$$
--   since $-K=\alpha_1\big(l_1u^*-\Psi_x(l_1)\big)+\alpha_2\big(l_2u^*-\Psi_y(l_2)\big)=\alpha_1I_x(u^*)+\alpha_2I_y(u^*)$ by condition 2 and `legendre_logMGF_at_tilted_mean`.
--
--   This is the pairwise rate identity of p. 3370: the exponent (3) of the pairwise false-selection probability equals the value of the minimization (4), attained at the point $u^*$ characterized by (9).
--
--   **Formalization Note.** The sampling model is `ObsArray P F W`, $\Psi$ is `cgf id`, and $\Psi'$ is `deriv (cgf id (F x))`. Non-degeneracy is assumed as strict monotonicity of $\Psi'$ on the interior of `integrableExpSet`. The two-sided bound for every $\eta>0$ is the precise form of the limit.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (both halves: the exact pairwise rate, identity of (3) and (4) at the minimizer characterized by eq. (9), p. 3371; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Theorems.hex_b3.hex_b9.Thm_BOLDSelect_Balance_pairwise_ldp_upper_bound
import Theorems.hex_4c.hex_8a.Thm_BOLDSelect_Balance_pairwise_ldp_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem pairwise_exact_rate_at_balance {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y)))
    (hsx : StrictMonoOn (deriv (cgf id (F x))) (interior (integrableExpSet id (F x))))
    (hsy : StrictMonoOn (deriv (cgf id (F y))) (interior (integrableExpSet id (F y))))
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hmatch : deriv (cgf id (F x)) l₁ = deriv (cgf id (F y)) l₂)
    (hbal : α₁ * l₁ + α₂ * l₂ = 0) (hl₂0 : 0 ≤ l₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (n * (α₁ * cgf id (F x) l₁ + α₂ * cgf id (F y) l₂ - η))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (n * (α₁ * cgf id (F x) l₁ + α₂ * cgf id (F y) l₂ + η))) := by sorry

end BOLDSelect.Balance

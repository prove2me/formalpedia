-- Prove2me | Theorems.hex_c2.hex_56.Thm_BOLDSelect_Balance_pairwise_exact_rate_legendre
-- name    : BOLDSelect.Balance.pairwise_exact_rate_legendre
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:09:43.285833+00:00
-- url     : https://prove2.me/theorems/c2567725-97f1-5671-b21f-76b8d2a94156
-- title:
--   Exact pairwise rate (4): $-\frac1n\log P(\theta^n_x\le\theta^n_y)\to\alpha_1I_x(u^*)+\alpha_2I_y(u^*)$
-- statement:
--   **Exact pairwise large-deviations rate in the form (4): $\Gamma=\alpha_1I_x(u^*)+\alpha_2I_y(u^*)$.**
--
--   Consider the sampling model of the paper: observations $W_{x,k}$ are mutually independent and $W_{x,k}$ has law $F_x$. Let $x\ne y$ be two systems whose laws $F_x$ and $F_y$ are not point masses, with sample counts satisfying $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$. Let
--   $$I_x(u)=\sup_\gamma\big(\gamma u-\Psi_x(\gamma)\big)$$
--   be the rate function of p. 3370, and similarly $I_y$. Suppose $u^*$ is a common tilted mean,
--   $$\Psi_x'(l_1)=\Psi_y'(l_2)=u^*,$$
--   for interior points $l_1$ and $l_2\ge0$ of the domains of the log-MGFs, with $\alpha_1l_1+\alpha_2l_2=0$. Then for every $\eta>0$ and all sufficiently large $n$,
--   $$e^{-n(\Gamma+\eta)}\ \le\ P\big(\theta^n_x\le\theta^n_y\big)\ \le\ e^{-n(\Gamma-\eta)},\qquad\Gamma=\alpha_1I_x(u^*)+\alpha_2I_y(u^*).$$
--   That is,
--   $$-\lim_{n\to\infty}\frac1n\log P(\theta^n_x\le\theta^n_y)=\alpha_1I_x(u^*)+\alpha_2I_y(u^*).$$
--
--   Since $I_x'(u^*)=l_1$ and $I_y'(u^*)=l_2$, the condition $\alpha_1l_1+\alpha_2l_2=0$ is exactly equation (9), $\alpha_1D_x(u^*)+\alpha_2D_y(u^*)=0$, which characterizes the minimizer of (4). This theorem is therefore the paper's identity (4) for the pairwise rate (3), with the infimum evaluated at its minimizer $u^*$.
--
--   **Formalization Note.** $I_x$ is `legendre (logMGF (F x) id)`, the transform in the mission's `rateI`. It is finite at $u^*$, which justifies `EReal.toReal`. "Not a point mass" is `∀ c, F x {c}ᶜ ≠ 0`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (both halves: the exact pairwise rate, identity of (3) and (4) at the minimizer characterized by eq. (9), p. 3371; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Theorems.hex_d5.hex_85.Thm_BOLDSelect_Balance_pairwise_exact_rate_at_balance
import Theorems.hex_a9.hex_27.Thm_BOLDSelect_Balance_cgf_deriv_strictMonoOn
import Theorems.hex_41.hex_79.Thm_BOLDSelect_Balance_legendre_logMGF_at_tilted_mean

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem pairwise_exact_rate_legendre {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y)
    (hndx : ∀ c : ℝ, F x {c}ᶜ ≠ 0) (hndy : ∀ c : ℝ, F y {c}ᶜ ≠ 0) (l₁ l₂ u : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y)))
    (hux : deriv (cgf id (F x)) l₁ = u) (huy : deriv (cgf id (F y)) l₂ = u)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hbal : α₁ * l₁ + α₂ * l₂ = 0) (hl₂0 : 0 ≤ l₂)
    (m₁ m₂ : ℕ → ℕ)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) u).toReal +
          α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F y) id) u).toReal + η)))) ≤
          P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ∧
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
            (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} ≤
          ENNReal.ofReal (Real.exp (-(n * (α₁ * (BellWilliams2001.ThresholdPolicy.legendre
            (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) u).toReal +
            α₂ * (BellWilliams2001.ThresholdPolicy.legendre
            (BellWilliams2001.ThresholdPolicy.logMGF (F y) id) u).toReal - η)))) := by sorry

end BOLDSelect.Balance

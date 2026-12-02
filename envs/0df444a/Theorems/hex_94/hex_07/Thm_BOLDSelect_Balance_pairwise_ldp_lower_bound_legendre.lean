-- Prove2me | Theorems.hex_94.hex_07.Thm_BOLDSelect_Balance_pairwise_ldp_lower_bound_legendre
-- name    : BOLDSelect.Balance.pairwise_ldp_lower_bound_legendre
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:22:49.515431+00:00
-- url     : https://prove2.me/theorems/9407a06b-0711-595f-aeaa-9aa297c10453
-- title:
--   Pairwise LDP lower bound with rate functions: $P(\theta^n_x\le\theta^n_y)\ge e^{-n(\alpha_1 I_x(v_1)+\alpha_2 I_y(v_2)+O(\delta)+\eta)}$
-- statement:
--   **Large-deviations lower bound for a pairwise comparison, in terms of the rate functions $I_x$.**
--
--   Consider the sampling model of the paper: observations $W_{x,k}$ are mutually independent and $W_{x,k}$ has law $F_x$. Let $\Psi_x(\gamma)=\log\int e^{\gamma w}F_x(dw)$ and let
--   $$I_x(u)=\sup_\gamma\big(\gamma u-\Psi_x(\gamma)\big)$$
--   be the rate function of p. 3370. Let $x\neq y$, let $l_1$ and $l_2$ be interior points of the domains of $\Psi_x$ and $\Psi_y$, and suppose the tilted means
--   $$v_1=\Psi_x'(l_1),\qquad v_2=\Psi_y'(l_2)$$
--   satisfy $v_1+2\delta\le v_2$ for some $\delta>0$. If the sample counts satisfy $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$, then for every $\eta>0$ and all sufficiently large $n$,
--   $$P\big(\theta^n_x\le\theta^n_y\big)\ \ge\ \exp\!\Big(-n\big[\alpha_1\big(I_x(v_1)+|l_1|\delta\big)+\alpha_2\big(I_y(v_2)+|l_2|\delta\big)+\eta\big]\Big).$$
--
--   In other words,
--   $$\liminf_n\frac1n\log P(\theta^n_x\le\theta^n_y)\ge-\big(\alpha_1I_x(v_1)+\alpha_2I_y(v_2)\big)-O(\delta),$$
--   which is the lower half of the paper's identity (4) for the pairwise rate, evaluated at the pair $(v_1,v_2)$. Note that $I_x(v_1)$ is finite at a tilted mean. Letting $\delta\to0$ and optimizing over attainable pairs $v_1<v_2$ gives the bound $-\inf_{u_1<u_2}\big(\alpha_1I_x(u_1)+\alpha_2I_y(u_2)\big)$ over tilted means. Combined with `pairwise_ldp_upper_bound`, this identifies the limit with the infimum (4).
--
--   **Formalization Note.** $I_x$ is `legendre (logMGF (F x) id)`, the same transform as in the mission's `rateI`. It is converted to a real number with `EReal.toReal`, which is harmless here because $I_x(v_1)$ is finite.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half: pairwise large-deviations lower bound expressed with the rate functions I_x, I_y of eq. (4); Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Theorems.hex_4c.hex_8a.Thm_BOLDSelect_Balance_pairwise_ldp_lower_bound
import Theorems.hex_41.hex_79.Thm_BOLDSelect_Balance_legendre_logMGF_at_tilted_mean

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem pairwise_ldp_lower_bound_legendre {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y))) (δ : ℝ) (hδ : 0 < δ)
    (hv : deriv (cgf id (F x)) l₁ + 2 * δ ≤ deriv (cgf id (F y)) l₂)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * ((BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F x) id) (deriv (cgf id (F x)) l₁)).toReal +
            |l₁| * δ) + α₂ * ((BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (F y) id) (deriv (cgf id (F y)) l₂)).toReal +
            |l₂| * δ) + η)))) ≤
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} := by sorry

end BOLDSelect.Balance

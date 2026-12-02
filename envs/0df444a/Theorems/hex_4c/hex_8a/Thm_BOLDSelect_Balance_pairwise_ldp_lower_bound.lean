-- Prove2me | Theorems.hex_4c.hex_8a.Thm_BOLDSelect_Balance_pairwise_ldp_lower_bound
-- name    : BOLDSelect.Balance.pairwise_ldp_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:15:49.033076+00:00
-- url     : https://prove2.me/theorems/4c8af700-b4a0-5cbf-a371-ff6aa966d164
-- title:
--   Pairwise LDP lower bound under $m_i(n)/n\to\alpha_i$: $P(\theta^n_x\le\theta^n_y)\ge e^{-n(\alpha_1(I_1+|l_1|\delta)+\alpha_2(I_2+|l_2|\delta)+\eta)}$
-- statement:
--   **Large-deviations lower bound for a pairwise comparison under converging sampling proportions.**
--
--   Consider the sampling model of the paper: observations $W_{x,k}$ are mutually independent and $W_{x,k}$ has law $F_x$. Let $x\neq y$ be two systems with cumulant generating functions $\Psi_x$ and $\Psi_y$. Let $l_1$ and $l_2$ be interior points of the domains of their moment generating functions, with tilted means satisfying
--   $$v_1=\Psi_x'(l_1),\qquad v_2=\Psi_y'(l_2),\qquad v_1+2\delta\le v_2,\quad\delta>0,$$
--   and set $I_1=l_1v_1-\Psi_x(l_1)$ and $I_2=l_2v_2-\Psi_y(l_2)$. Suppose the sample counts satisfy $m_1(n)/n\to\alpha_1>0$ and $m_2(n)/n\to\alpha_2>0$. Then for every $\eta>0$, for all sufficiently large $n$,
--   $$P\big(\theta^n_x\le\theta^n_y\big)\ \ge\ \exp\!\Big(-n\big[\alpha_1\big(I_1+|l_1|\delta\big)+\alpha_2\big(I_2+|l_2|\delta\big)+\eta\big]\Big).$$
--
--   Consequently,
--   $$\liminf_{n\to\infty}\frac1n\log P(\theta^n_x\le\theta^n_y)\ \ge\ -\big(\alpha_1\Psi_x^*(v_1)+\alpha_2\Psi_y^*(v_2)\big)-\big(\alpha_1|l_1|+\alpha_2|l_2|\big)\delta .$$
--   This is the large-deviations lower bound behind the pairwise rate $G_x$ of the paper, equations (3)–(4) on p. 3370, for every pair of tilted means $v_1<v_2$. Together with the upper bound `pairwise_ldp_upper_bound`, it identifies the limit (3) with the infimum (4) of $\alpha_1I_1(u_1)+\alpha_2I_2(u_2)$ over $u_1\le u_2$ wherever the infimum is approached through tilted means.
--
--   **Formalization Note.** The sampling model is `ObsArray P F W`, $\Psi$ is `cgf id`, and tilted means are `deriv (cgf id (F x)) l`. The convergence of proportions is `Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 α)`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (lower-bound half: pairwise large-deviations lower bound under converging sampling proportions; Dembo and Zeitouni 2009, Section 2.2.1, proof of Cramér's theorem, lower bound)

import Theorems.hex_18.hex_b8.Thm_BOLDSelect_Balance_pairwise_eventual_lower_bound

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem pairwise_ldp_lower_bound {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (x y : Fin M) (hxy : x ≠ y) (l₁ l₂ : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id (F x)))
    (hl₂ : l₂ ∈ interior (integrableExpSet id (F y))) (δ : ℝ) (hδ : 0 < δ)
    (hv : deriv (cgf id (F x)) l₁ + 2 * δ ≤ deriv (cgf id (F y)) l₂)
    (m₁ m₂ : ℕ → ℕ) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hm₁ : Tendsto (fun n => (m₁ n : ℝ) / n) atTop (𝓝 α₁))
    (hm₂ : Tendsto (fun n => (m₂ n : ℝ) / n) atTop (𝓝 α₂)) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-(n * (α₁ * (l₁ * deriv (cgf id (F x)) l₁ - cgf id (F x) l₁ +
          |l₁| * δ) + α₂ * (l₂ * deriv (cgf id (F y)) l₂ - cgf id (F y) l₂ + |l₂| * δ) + η)))) ≤
        P {ω | (∑ k ∈ Finset.range (m₁ n), W x k ω) / (m₁ n) ≤
          (∑ k ∈ Finset.range (m₂ n), W y k ω) / (m₂ n)} := by sorry

end BOLDSelect.Balance

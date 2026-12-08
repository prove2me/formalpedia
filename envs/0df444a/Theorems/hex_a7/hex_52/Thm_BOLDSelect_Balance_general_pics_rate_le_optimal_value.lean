-- Prove2me | Theorems.hex_a7.hex_52.Thm_BOLDSelect_Balance_general_pics_rate_le_optimal_value
-- name    : BOLDSelect.Balance.general_pics_rate_le_optimal_value
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:01:36.686688+00:00
-- url     : https://prove2.me/theorems/a752ff7d-f10e-5da2-9611-481594593134
-- title:
--   General: no static allocation beats the optimal value of (2) in the PICS rate (1)
-- statement:
--   **Under the paper's standing assumptions, no static allocation has a faster PICS decay rate than the optimal value of problem (2).**
--
--   Let $\theta\mapsto F_x(\theta)$ be a parametric family of probability laws for each system $x$, with true means $\mu_x$ and a unique best system $x^*$ ($\mu_x<\mu_{x^*}$ for $x\ne x^*$). Assume the paper's standing assumptions: the parameter space conditions and Assumptions 1–2 on the intervals $(a_x,b_x)\ni\mu_x$ (pp. 3370–3371). Let the observations $W_{x,k}\sim F_x(\mu_x)$ be mutually independent, and assume no $F_x(\mu_x)$ is a point mass. Write $I_x(v)=\sup_l(lv-\Lambda_x(l))$ for the Cramér rate function of $F_x(\mu_x)$.
--
--   Then there is a probability vector $q$ with all $q_x>0$ with the following property. Let $\beta$ be any probability vector with positive entries that admits tilts in the sense of the paper's equations (3)–(4) and (9). That is, for each $x\ne x^*$ there are interior points $l^*_x$ and $l_x$ of the domains of $\Lambda_{x^*}$ and $\Lambda_x$ with common tilted mean $u_x=\Lambda_{x^*}'(l^*_x)=\Lambda_x'(l_x)$, balance $\beta_{x^*}l^*_x+\beta_xl_x=0$, and $l_x\ge0$. Then for every choice of sample counts with $N^n_x/n\to\beta_x$:
--
--   1. the PICS rate (1) holds,
--   $$-\frac1n\log P(\mathrm{IS}_n)\to R(\beta):=\min_{x\ne x^*}\big[\beta_{x^*}I_{x^*}(u_x)+\beta_xI_x(u_x)\big];$$
--   2. this rate is at most the optimal value of problem (2) attained by $q$:
--   $$R(\beta)\le\min_{x\ne x^*}\ \inf_{v\in[\mu_x,\mu_{x^*}]}\big[q_{x^*}I_{x^*}(v)+q_xI_x(v)\big]=\Gamma(q;\mu).$$
--
--   This is the general form of the statement on p. 3369 that the solution $\alpha^*$ of (2) gives the largest large-deviations rate (1) of the probability of incorrect selection among static allocations.
--
--   **Formalization Note.** $I_x$ is `legendre (logMGF (Fam x (μ x)) id)`. In (1) it is used through `toReal`; in (2) it is used as `rateE`, valued in $[0,\infty]$, and the comparison is made after applying `ENNReal.ofReal` to $R(\beta)$. $R$ is introduced by a `let`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369: eq. (1) and the allocation problem (2); pp. 3370-3371: (3)-(4), (9) and the standing assumptions (parameter space, Assumptions 1-2)

import Theorems.hex_99.hex_62.Thm_BOLDSelect_Balance_pics_rate_general
import Theorems.hex_34.hex_b2.Thm_BOLDSelect_Balance_general_optimal_allocation_exists
import Theorems.hex_16.hex_43.Thm_BOLDSelect_Balance_pairwise_rate_min_at_balanced_tilt

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem general_pics_rate_le_optimal_value {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x)) (hne : ∃ x, x ≠ xstar)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (hnd : ∀ x, ∀ c : ℝ, Fam x (μ x) {c}ᶜ ≠ 0) :
    ∃ q : Fin M → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
      ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 →
      ∀ (lstar l u : Fin M → ℝ),
        (∀ x, x ≠ xstar → lstar x ∈ interior (integrableExpSet id (Fam xstar (μ xstar)))) →
        (∀ x, x ≠ xstar → l x ∈ interior (integrableExpSet id (Fam x (μ x)))) →
        (∀ x, x ≠ xstar → deriv (cgf id (Fam xstar (μ xstar))) (lstar x) = u x) →
        (∀ x, x ≠ xstar → deriv (cgf id (Fam x (μ x))) (l x) = u x) →
        (∀ x, x ≠ xstar → β xstar * lstar x + β x * l x = 0) →
        (∀ x, x ≠ xstar → 0 ≤ l x) →
      ∀ N : Fin M → ℕ → ℕ, (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (β x))) →
      let R := ⨅ x : {x : Fin M // x ≠ xstar},
        (β xstar * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (Fam xstar (μ xstar)) id) (u x)).toReal +
        β x * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF (Fam x (μ x)) id) (u x)).toReal)
      Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
          (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
            (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 R) ∧
        ENNReal.ofReal R ≤ ⨅ x : {x : Fin M // x ≠ xstar},
          ⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (q xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (q x) * rateE Fam x v (μ x) := by sorry

end BOLDSelect.Balance

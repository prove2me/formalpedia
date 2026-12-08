-- Prove2me | Theorems.hex_cc.hex_ef.Thm_BOLDSelect_Balance_gamma_pics_optimal_allocation_exists
-- name    : BOLDSelect.Balance.gamma_pics_optimal_allocation_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T14:38:07.929714+00:00
-- url     : https://prove2.me/theorems/ccef382a-e358-5b5c-a4b5-f083dc53ad44
-- title:
--   Gamma: an allocation maximizing the PICS decay rate exists (solution of (2))
-- statement:
--   **For gamma outputs, a static allocation with the fastest exponential decay of the probability of incorrect selection exists.**
--
--   Consider $M$ gamma systems. The observations $W_{x,k}$ are mutually independent, and $W_{x,k}$ is gamma distributed with shape $k_x>0$ and mean $\mu_x>0$. System $x^*$ is the unique best: $\mu_x<\mu_{x^*}$ for $x\ne x^*$. For an allocation $\gamma$ with positive entries, let $U_x(\gamma)$ be the weighted harmonic mean
--   $$U_x(\gamma)=\frac{\gamma_{x^*}k_{x^*}+\gamma_xk_x}{\gamma_{x^*}k_{x^*}/\mu_{x^*}+\gamma_xk_x/\mu_x},\qquad\varphi(s)=s-1-\log s,$$
--   and set
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}k_{x^*}\varphi\big(U_x(\gamma)/\mu_{x^*}\big)+\gamma_xk_x\varphi\big(U_x(\gamma)/\mu_x\big)\Big],$$
--   the objective $\Gamma(\gamma;\mu)$ of problem (2) for gamma outputs.
--
--   Then there is a probability vector $q$ with all $q_x>0$ such that:
--
--   1. $E(\beta)\le E(q)$ for every probability vector $\beta$ with positive entries, so $q$ solves problem (2);
--   2. for every allocation $\gamma>0$ and every choice of sample counts with $N^n_x/n\to\gamma_x$, the probability of incorrect selection $\mathrm{IS}_n=\{\exists x\ne x^*:\theta^n_{x^*}\le\theta^n_x\}$ satisfies
--   $$-\frac1n\log P(\mathrm{IS}_n)\longrightarrow E(\gamma).$$
--
--   In particular, sampling with proportions $q$ gives the largest exponential decay rate of $P(\mathrm{IS}_n)$ among all static allocations with positive proportions. This is the optimal allocation $\alpha^*$ that the paper (pp. 3369–3370) defines as the solution of (2) and that the BOLD policy is designed to learn. Unlike the companion results that assume the optimality conditions (5)–(6), no condition on $q$ is assumed here: existence comes from the assumptions of the paper, which hold for gamma outputs.
--
--   **Formalization Note.** The gamma law with shape $k$ and mean $\mu$ is `gammaMeasure k (k / μ)`. $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3370: eq. (1), the convex program (2) defining the optimal static allocation alpha*, and Gamma(alpha; mu) = min_x Gamma_x with (4); existence under the standing assumptions (parameter space, Assumptions 1-2, pp. 3370-3371), instantiated for gamma (including exponential) outputs (p. 3372)

import Theorems.hex_a4.hex_d4.Thm_BOLDSelect_Balance_gamma_pics_rate
import Theorems.hex_34.hex_b2.Thm_BOLDSelect_Balance_general_optimal_allocation_exists
import Theorems.hex_ad.hex_d0.Thm_BOLDSelect_Balance_assumptions_gamma
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gamma_pics_optimal_allocation_exists {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Fin M → Measure ℝ) (W : Fin M → ℕ → Ω → ℝ)
    (hW : ObsArray P F W) (k μ : Fin M → ℝ) (hk : ∀ x, 0 < k x) (hμ : ∀ x, 0 < μ x)
    (hF : ∀ x, F x = gammaMeasure (k x) (k x / μ x))
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
    ∃ q : Fin M → ℝ, (∀ x, 0 < q x) ∧ ∑ x, q x = 1 ∧
      (∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → E β ≤ E q) ∧
      ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∀ N : Fin M → ℕ → ℕ,
        (∀ x, Tendsto (fun n : ℕ => (N x n : ℝ) / n) atTop (𝓝 (γ x))) →
        Tendsto (fun n : ℕ => -Real.log (P.real {ω | ∃ x, x ≠ xstar ∧
          (∑ j ∈ Finset.range (N xstar n), W xstar j ω) / N xstar n ≤
            (∑ j ∈ Finset.range (N x n), W x j ω) / N x n}) / n) atTop (𝓝 (E γ)) := by sorry

end BOLDSelect.Balance

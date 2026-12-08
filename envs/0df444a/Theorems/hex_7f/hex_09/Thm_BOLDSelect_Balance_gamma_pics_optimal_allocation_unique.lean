-- Prove2me | Theorems.hex_7f.hex_09.Thm_BOLDSelect_Balance_gamma_pics_optimal_allocation_unique
-- name    : BOLDSelect.Balance.gamma_pics_optimal_allocation_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:35:46.220696+00:00
-- url     : https://prove2.me/theorems/7f0914ce-a62d-5457-a5e5-19bcc7deda87
-- title:
--   Gamma: the allocation maximizing the PICS decay rate is unique
-- statement:
--   **For gamma outputs, the static allocation that maximizes the PICS decay rate is unique.**
--
--   Consider $M$ gamma systems with shapes $k_x>0$ and means $\mu_x>0$, and a unique best system $x^*$ ($\mu_x<\mu_{x^*}$ for $x\ne x^*$, with at least one $x\ne x^*$). For an allocation $\gamma$ with positive entries, let $U_x(\gamma)=\frac{\gamma_{x^*}k_{x^*}+\gamma_xk_x}{\gamma_{x^*}k_{x^*}/\mu_{x^*}+\gamma_xk_x/\mu_x}$, $\varphi(s)=s-1-\log s$, and
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}k_{x^*}\varphi\big(U_x(\gamma)/\mu_{x^*}\big)+\gamma_xk_x\varphi\big(U_x(\gamma)/\mu_x\big)\Big].$$
--   $E(\gamma)$ is the large-deviations rate (1) of the probability of incorrect selection under static sampling with proportions $\gamma$, and the objective $\Gamma(\gamma;\mu)$ of problem (2).
--
--   Let $\alpha$ and $\beta$ be probability vectors with positive entries, each of which maximizes $E$ among all probability vectors with positive entries:
--   $$E(\delta)\le E(\alpha)\quad\text{and}\quad E(\delta)\le E(\beta)\qquad\text{for every such }\delta.$$
--   Then $\alpha=\beta$.
--
--   Together with the existence of a maximizer and the identification of $E$ as the PICS rate, this shows that the optimal static allocation $\alpha^*$ of the paper (p. 3369) is well defined for gamma outputs, including exponential outputs ($k_x=1$). This is the allocation that BOLD is proved to learn.
--
--   **Formalization Note.** $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`. No probability space is involved: this is a statement about the deterministic optimization problem (2) in closed form.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369: the optimal static allocation alpha* as the solution of (2), Gamma(alpha; mu) = min_x Gamma_x with (4); uniqueness for gamma (including exponential) outputs (p. 3372)

import Theorems.hex_04.hex_d3.Thm_BOLDSelect_Balance_gamma_optimal_allocation_unique
import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gamma_pics_optimal_allocation_unique {M : ℕ} (k μ : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hμ : ∀ x, 0 < μ x) (xstar : Fin M) (hne : ∃ x, x ≠ xstar)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (k xstar * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ xstar))) +
        γ x * (k x * ((γ xstar * k xstar + γ x * k x) /
            (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x - 1 -
            Real.log ((γ xstar * k xstar + γ x * k x) /
              (γ xstar * k xstar / μ xstar + γ x * k x / μ x) / μ x))))
    ∀ α β : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ x, 0 < β x) → ∑ x, β x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E α) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E β) → α = β := by sorry

end BOLDSelect.Balance

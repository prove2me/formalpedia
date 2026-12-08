-- Prove2me | Theorems.hex_56.hex_b2.Thm_BOLDSelect_Balance_poisson_pics_optimal_allocation_unique
-- name    : BOLDSelect.Balance.poisson_pics_optimal_allocation_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:40:01.627222+00:00
-- url     : https://prove2.me/theorems/56b243c7-802d-5cc0-91c6-777be9937bb2
-- title:
--   Poisson: the allocation maximizing the PICS decay rate is unique
-- statement:
--   **For Poisson outputs, the static allocation that maximizes the PICS decay rate is unique.**
--
--   Consider $M$ Poisson systems with means $\lambda_x>0$, and a unique best system $x^*$ ($\lambda_x<\lambda_{x^*}$ for $x\ne x^*$, with at least one $x\ne x^*$). For an allocation $\gamma$ with positive entries, let $U_x(\gamma)=\exp\big(\frac{\gamma_{x^*}\log\lambda_{x^*}+\gamma_x\log\lambda_x}{\gamma_{x^*}+\gamma_x}\big)$ be the weighted geometric mean, let $\Lambda^*_\lambda(u)=u\log\frac u\lambda-u+\lambda$, and set
--   $$E(\gamma)=\min_{x\ne x^*}\Big[\gamma_{x^*}\Lambda^*_{\lambda_{x^*}}(U_x(\gamma))+\gamma_x\Lambda^*_{\lambda_x}(U_x(\gamma))\Big].$$
--   $E(\gamma)$ is the large-deviations rate (1) of the probability of incorrect selection under static sampling with proportions $\gamma$, and the objective $\Gamma(\gamma;\mu)$ of problem (2).
--
--   Let $\alpha$ and $\beta$ be probability vectors with positive entries, each of which maximizes $E$ among all probability vectors with positive entries:
--   $$E(\delta)\le E(\alpha)\quad\text{and}\quad E(\delta)\le E(\beta)\qquad\text{for every such }\delta.$$
--   Then $\alpha=\beta$.
--
--   Together with the existence of a maximizer and the identification of $E$ as the PICS rate, this shows that the optimal static allocation $\alpha^*$ of the paper (p. 3369) is well defined for Poisson outputs. This is the allocation that BOLD is proved to learn.
--
--   **Formalization Note.** The map $U$ is passed with its defining equation. $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`. No probability space is involved: this is a statement about the deterministic optimization problem (2) in closed form.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3369: the optimal static allocation alpha* as the solution of (2), Gamma(alpha; mu) = min_x Gamma_x with (4); uniqueness for Poisson outputs (p. 3372)

import Theorems.hex_30.hex_52.Thm_BOLDSelect_Balance_poisson_optimal_allocation_unique
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem poisson_pics_optimal_allocation_unique {M : ℕ} (lam : Fin M → ℝ) (hlam : ∀ x, 0 < lam x)
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hxstar : ∀ x, x ≠ xstar → lam x < lam xstar)
    (U : (Fin M → ℝ) → Fin M → ℝ)
    (hU : ∀ γ x, U γ x = Real.exp ((γ xstar * Real.log (lam xstar) + γ x * Real.log (lam x)) /
      (γ xstar + γ x))) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (γ xstar * (U γ x * Real.log (U γ x / lam xstar) - U γ x + lam xstar) +
        γ x * (U γ x * Real.log (U γ x / lam x) - U γ x + lam x))
    ∀ α β : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ x, 0 < β x) → ∑ x, β x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E α) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E β) → α = β := by sorry

end BOLDSelect.Balance

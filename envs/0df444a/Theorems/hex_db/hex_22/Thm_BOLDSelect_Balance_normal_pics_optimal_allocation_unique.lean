-- Prove2me | Theorems.hex_db.hex_22.Thm_BOLDSelect_Balance_normal_pics_optimal_allocation_unique
-- name    : BOLDSelect.Balance.normal_pics_optimal_allocation_unique
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T15:53:58.295751+00:00
-- url     : https://prove2.me/theorems/db22a814-aa09-53ad-966c-04d15bb269e7
-- title:
--   Normal: the allocation maximizing the PICS decay rate is unique
-- statement:
--   **For normal outputs, the static allocation that maximizes the PICS decay rate is unique.**
--
--   Consider $M$ normal systems with means $\mu_x$ and known variances $s_x>0$, and a unique best system $x^*$ ($\mu_x<\mu_{x^*}$ for $x\ne x^*$, with at least one $x\ne x^*$). For an allocation $\gamma$ with positive entries set
--   $$E(\gamma)=\min_{x\ne x^*}\frac{(\mu_{x^*}-\mu_x)^2}{2\,(s_{x^*}/\gamma_{x^*}+s_x/\gamma_x)}.$$
--   $E(\gamma)$ is the large-deviations rate (1) of the probability of incorrect selection under static sampling with proportions $\gamma$, and the objective $\Gamma(\gamma;\mu)$ of problem (2).
--
--   Let $\alpha$ and $\beta$ be probability vectors with positive entries, each of which maximizes $E$ among all probability vectors with positive entries:
--   $$E(\delta)\le E(\alpha)\quad\text{and}\quad E(\delta)\le E(\beta)\qquad\text{for every such }\delta.$$
--   Then $\alpha=\beta$.
--
--   Together with the existence of a maximizer and the identification of $E$ as the PICS rate, this shows that the optimal static allocation $\alpha^*$ of the paper (p. 3369) is well defined for normal outputs. It is the unique solution of the optimality conditions (7)–(8). This is the allocation that BOLD is proved to learn.
--
--   **Formalization Note.** $E$ is introduced by a `let` and written as an infimum over `{x // x ≠ xstar}`. No probability space is involved: this is a statement about the deterministic optimization problem (2) in closed form.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, pp. 3369-3371: the optimal static allocation alpha* as the solution of (2), Gamma(alpha; mu) = min_x Gamma_x, and the normal optimality conditions (7)-(8)

import Theorems.hex_b1.hex_f9.Thm_BOLDSelect_Balance_normal_optimal_total_balance
import Theorems.hex_9a.hex_ff.Thm_BOLDSelect_Balance_normal_optimal_individual_balance
import Theorems.hex_07.hex_c1.Thm_BOLDSelect_Balance_normal_balance_solution_unique

open Finset

namespace BOLDSelect.Balance

theorem normal_pics_optimal_allocation_unique {M : ℕ} (μ s : Fin M → ℝ) (hs : ∀ x, 0 < s x)
    (xstar : Fin M) (hne : ∃ x, x ≠ xstar) (hμ : ∀ x, x ≠ xstar → μ x < μ xstar) :
    let E : (Fin M → ℝ) → ℝ := fun γ => ⨅ x : {x : Fin M // x ≠ xstar},
      (μ xstar - μ x) ^ 2 / (2 * (s xstar / γ xstar + s x / γ x))
    ∀ α β : Fin M → ℝ, (∀ x, 0 < α x) → ∑ x, α x = 1 → (∀ x, 0 < β x) → ∑ x, β x = 1 →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E α) →
      (∀ δ : Fin M → ℝ, (∀ x, 0 < δ x) → ∑ x, δ x = 1 → E δ ≤ E β) → α = β := by sorry

end BOLDSelect.Balance

-- Prove2me | Theorems.hex_9e.hex_d3.Thm_BOLDSelect_Balance_optimal_allocation_unique_of_concave
-- name    : BOLDSelect.Balance.optimal_allocation_unique_of_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:56:12.264814+00:00
-- url     : https://prove2.me/theorems/9ed36500-607e-5c4f-9e13-8a45b8d4441d
-- title:
--   Uniqueness of the optimal allocation of problem (2) (abstract concave form)
-- statement:
--   The optimal allocation of problem (2) is unique. This is proved for an abstract family of pairwise rates.
--
--   Fix $M$ alternatives with a designated best alternative $x^*$, and pairwise rates $G_x(\gamma)$ for allocations $\gamma$ and $x\ne x^*$. Assume:
--
--   1. *(locality, monotonicity, continuity)* $G_x(\gamma)$ depends only on $(\gamma_{x^*},\gamma_x)$, and is strictly increasing and continuous in $\gamma_x$ (as in `optimal_individual_balance_of_strictMono`);
--   2. *(midpoint concavity with a rigid equality case)* for positive allocations $\alpha,\beta$,
--
--   $$
--   \tfrac12\big(G_x(\alpha)+G_x(\beta)\big)\le G_x\big(\tfrac12(\alpha+\beta)\big),
--   $$
--
--   and equality forces $\alpha_x/\alpha_{x^*}=\beta_x/\beta_{x^*}$.
--
--   If $\alpha$ and $\beta$ are both positive allocations of total mass $1$ that are optimal among positive allocations, meaning each maximises $\min_{x\ne x^*}G_x$, then $\alpha=\beta$.
--
--   The source works with *the* optimal allocation of problem (2), characterised by conditions (5)–(6) (pp. 3370–3371), and BOLD is designed to learn it. This theorem gives the uniqueness behind that phrasing. For the rates (4), $G_x(\gamma)=\inf_v\{\gamma_{x^*}I_{x^*}(v)+\gamma_xI_x(v)\}$ is an infimum of linear functions and hence concave. Equality in the midpoint inequality forces both allocations to share the minimiser $v$, which depends only on the ratio $\gamma_x/\gamma_{x^*}$.
--
--   **Formalization Note** Optimality is stated as in `optimal_individual_balance_of_strictMono`. The midpoint is the function `fun z => (α z + β z) / 2`, and the ratio condition is written multiplicatively.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6) after Glynn and Juneja (2004), pp. 3370-3371.

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

theorem optimal_allocation_unique_of_concave {M : ℕ} (G : (Fin M → ℝ) → Fin M → ℝ)
    (xstar : Fin M)
    (hloc : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → γ' w = γ w →
      G γ' w = G γ w)
    (hmono : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → 0 < γ xstar →
      0 < γ w → γ w < γ' w → G γ w < G γ' w)
    (hcont : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      ContinuousAt (fun t => G (Function.update γ w t) w) (γ w))
    (hmid : ∀ α β : Fin M → ℝ, (∀ z, 0 < α z) → (∀ z, 0 < β z) → ∀ w, w ≠ xstar →
      (G α w + G β w) / 2 ≤ G (fun z => (α z + β z) / 2) w ∧
      ((G α w + G β w) / 2 = G (fun z => (α z + β z) / 2) w → α w * β xstar = β w * α xstar))
    (α β : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hβ : ∀ x, 0 < β x) (hβ1 : ∑ x, β x = 1)
    (hoptα : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∑ x, γ x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G γ y ≤ G α x)
    (hoptβ : ∀ γ : Fin M → ℝ, (∀ x, 0 < γ x) → ∑ x, γ x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G γ y ≤ G β x) :
    α = β := by sorry

end BOLDSelect.Balance

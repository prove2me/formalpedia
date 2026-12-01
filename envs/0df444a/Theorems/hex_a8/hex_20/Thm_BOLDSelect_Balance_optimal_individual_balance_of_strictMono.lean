-- Prove2me | Theorems.hex_a8.hex_20.Thm_BOLDSelect_Balance_optimal_individual_balance_of_strictMono
-- name    : BOLDSelect.Balance.optimal_individual_balance_of_strictMono
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T05:18:50.5324+00:00
-- url     : https://prove2.me/theorems/a820b6f0-44e8-5d55-8ce3-1d4c5dd71ae4
-- title:
--   Optimal allocations equalise the pairwise rates (necessity of (6), abstract form)
-- statement:
--   An optimal allocation of problem (2) equalises the pairwise rates. This is the individual balance condition (6), proved for an abstract family of pairwise rates.
--
--   Fix $M$ alternatives with a designated best alternative $x^*$. For every allocation $\gamma=(\gamma_x)_x$ and every $w\ne x^*$, let $G_w(\gamma)$ be a real number, the pairwise rate of $x^*$ against $w$. Assume:
--
--   1. *(locality)* $G_w(\gamma)$ depends only on $\gamma_{x^*}$ and $\gamma_w$;
--   2. *(strict monotonicity)* if $\gamma_{x^*}>0$ and $0<\gamma_w<\gamma'_w$, then increasing the allocation of $w$ from $\gamma_w$ to $\gamma'_w$, with $\gamma_{x^*}$ fixed, strictly increases $G_w$;
--   3. *(continuity)* for every positive allocation $\gamma$, the map $t\mapsto G_w(\gamma \text{ with } \gamma_w \text{ replaced by } t)$ is continuous at $t=\gamma_w$.
--
--   Let $\alpha$ be a positive allocation with $\sum_x\alpha_x=1$ that is optimal among positive allocations:
--
--   $$
--   \min_{y\ne x^*}G_y(\beta)\le\min_{x\ne x^*}G_x(\alpha)\qquad\text{for every }\beta>0\text{ with }\textstyle\sum_x\beta_x=1 .
--   $$
--
--   Then all pairwise rates of $\alpha$ coincide:
--
--   $$
--   G_x(\alpha)=G_y(\alpha)\qquad\text{for all }x,y\ne x^* .
--   $$
--
--   The source characterises the optimal allocation of problem (2) by the optimality conditions (5)–(6) of Glynn and Juneja (2004) (pp. 3370–3371), and BOLD is built to learn them. This theorem gives the necessity of (6) for any family of pairwise rates with the three structural properties above. With $G_x(\gamma)=\inf_u\{\gamma_{x^*}I_{x^*}(u;\mu_{x^*})+\gamma_xI_x(u;\mu_x)\}$ from (4), the theorem applies to the normal, exponential, gamma, Poisson, and Bernoulli families.
--
--   **Formalization Note** The optimality hypothesis is stated as: for every positive $\beta$ of total mass $1$ there is $y\ne x^*$ with $G_y(\beta)\le G_x(\alpha)$ for all $x\ne x^*$. Allocations are functions `Fin M → ℝ`; replacing one coordinate is `Function.update`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, problem (2), rates (4), optimality conditions (5)-(6) after Glynn and Juneja (2004), pp. 3370-3371.

import Mathlib

open Finset Filter Topology

namespace BOLDSelect.Balance

theorem optimal_individual_balance_of_strictMono {M : ℕ} (G : (Fin M → ℝ) → Fin M → ℝ)
    (xstar : Fin M) (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hloc : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → γ' w = γ w →
      G γ' w = G γ w)
    (hmono : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → 0 < γ xstar →
      0 < γ w → γ w < γ' w → G γ w < G γ' w)
    (hcont : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      ContinuousAt (fun t => G (Function.update γ w t) w) (γ w))
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar →
      G β y ≤ G α x) :
    ∀ x y, x ≠ xstar → y ≠ xstar → G α x = G α y := by sorry

end BOLDSelect.Balance

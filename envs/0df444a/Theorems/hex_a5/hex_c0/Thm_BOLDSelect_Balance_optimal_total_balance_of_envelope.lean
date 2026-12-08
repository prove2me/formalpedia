-- Prove2me | Theorems.hex_a5.hex_c0.Thm_BOLDSelect_Balance_optimal_total_balance_of_envelope
-- name    : BOLDSelect.Balance.optimal_total_balance_of_envelope
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:22:10.198132+00:00
-- url     : https://prove2.me/theorems/a5c0f6bc-9b38-56e3-9102-7ff87ea7fd1b
-- title:
--   Total balance (5) at an optimal allocation: $\sum_{x\ne x^*}I_{x^*}(u_{x^*,x})/I_x(u_{x^*,x})=1$
-- statement:
--   **The total balance condition (5) holds at an optimal allocation.**
--
--   Consider the allocation problem (2) of the paper. For each $x\ne x^*$, the pairwise rate is the lower envelope (4),
--   $$\Gamma_x(\alpha_{x^*},\alpha_x)=\inf_u\ \alpha_{x^*}I_{x^*}(u)+\alpha_xI_x(u),$$
--   where $I_x$ is the rate function of system $x$. Let $\alpha$ be an allocation with $\alpha_x>0$ and $\sum_x\alpha_x=1$ that is optimal for (2): for every feasible $\beta$ there is $y\ne x^*$ with $\Gamma_y(\beta_{x^*},\beta_y)\le\Gamma_x(\alpha_{x^*},\alpha_x)$ for all $x\neq x^*$. Assume, for each $x\ne x^*$, that:
--
--   1. near $(\alpha_{x^*},\alpha_x)$ the infimum in (4) is attained at a minimizer $u_{x^*,x}(a,b)$;
--   2. $I_{x^*}(u_{x^*,x}(a,b))$ and $I_x(u_{x^*,x}(a,b))$ are continuous at $(\alpha_{x^*},\alpha_x)$;
--   3. $I_x\big(u_{x^*,x}(\alpha_{x^*},\alpha_x)\big)>0$.
--
--   Then the total balance condition (5) holds:
--   $$\sum_{x\ne x^*}\frac{I_{x^*}\big(u_{x^*,x}(\alpha_{x^*},\alpha_x)\big)}{I_x\big(u_{x^*,x}(\alpha_{x^*},\alpha_x)\big)}=1 .$$
--
--   This is the first of the two KKT conditions that the paper states on p. 3370 for problem (2). It arises from the equality constraint $\sum_x\alpha_x=1$: the marginal gain from giving more budget to $x^*$ must exactly balance the marginal losses of the competitors $x$.
--
--   **Formalization Note.** The pairwise rates are arbitrary functions `G x a b` satisfying the envelope hypotheses with rate functions `I x : ℝ → ℝ` and minimizer selections `U x`. The infimum and attainment are expressed by the inequalities `hle`, `hle₀` and the equalities `heq`, `heq₀`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: total balance condition (5), the KKT condition of problem (2) arising from the equality constraint

import Theorems.hex_68.hex_d4.Thm_BOLDSelect_Balance_envelope_hasFDerivAt
import Theorems.hex_32.hex_a0.Thm_BOLDSelect_Balance_optimal_total_balance_of_hasFDerivAt

open Filter Topology Finset

namespace BOLDSelect.Balance

theorem optimal_total_balance_of_envelope {M : ℕ} (xstar : Fin M)
    (G : Fin M → ℝ → ℝ → ℝ) (I : Fin M → ℝ → ℝ) (U : Fin M → ℝ × ℝ → ℝ) (α : Fin M → ℝ)
    (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1) (hM : ∃ x, x ≠ xstar)
    (hle : ∀ x, x ≠ xstar → ∀ᶠ z in 𝓝 (α xstar, α x),
      ∀ u, G x z.1 z.2 ≤ z.1 * I xstar u + z.2 * I x u)
    (hle₀ : ∀ x, x ≠ xstar → ∀ u, G x (α xstar) (α x) ≤ α xstar * I xstar u + α x * I x u)
    (heq : ∀ x, x ≠ xstar → ∀ᶠ z in 𝓝 (α xstar, α x),
      G x z.1 z.2 = z.1 * I xstar (U x z) + z.2 * I x (U x z))
    (heq₀ : ∀ x, x ≠ xstar → G x (α xstar) (α x) =
      α xstar * I xstar (U x (α xstar, α x)) + α x * I x (U x (α xstar, α x)))
    (hcont₁ : ∀ x, x ≠ xstar → Tendsto (fun z => I xstar (U x z)) (𝓝 (α xstar, α x))
      (𝓝 (I xstar (U x (α xstar, α x)))))
    (hcont₂ : ∀ x, x ≠ xstar → Tendsto (fun z => I x (U x z)) (𝓝 (α xstar, α x))
      (𝓝 (I x (U x (α xstar, α x)))))
    (hpos : ∀ x, x ≠ xstar → 0 < I x (U x (α xstar, α x)))
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 →
      ∃ y, y ≠ xstar ∧ ∀ x, x ≠ xstar → G y (β xstar) (β y) ≤ G x (α xstar) (α x)) :
    ∑ x ∈ univ.erase xstar, I xstar (U x (α xstar, α x)) / I x (U x (α xstar, α x)) = 1 := by sorry

end BOLDSelect.Balance

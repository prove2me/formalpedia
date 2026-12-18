-- Prove2me | Theorems.hex_d2.hex_3a.Thm_CarbonPricingTraffic_theorem_3_3_separation
-- name    : CarbonPricingTraffic.theorem_3_3_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:32.471168+00:00
-- url     : https://prove2.me/theorems/d23a23ff-7479-5abe-9f10-b70289b08c03
-- title:
--   Theorem 3.3 (proof): the separating vector forces $G(x^*)=B$
-- statement:
--   Let $F$ be the set of feasible flows, $G:F\to\mathbb R^J$ the total externality, and let $\lambda\in\mathbb R^J_{\ge0}$ strictly separate the budget vector $B$ from all other feasible budget vectors:
--   $$
--   \lambda^\top B<\lambda^\top B'\qquad\text{for every feasible }B'\ne B .
--   $$
--   Let $x^*\in F$ minimize $x\mapsto\lambda^\top G(x)$ over $F$, let some $y\in F$ respect $B$, and let $G(x^*)$ be a feasible budget vector. Then
--   $$
--   \lambda^\top G(x^*)\le\lambda^\top B ,
--   $$
--   and consequently $G(x^*)=B$.
--
--   This is the last step of the proof of Theorem 3.3. Once every equilibrium for the price $\alpha\lambda$ is known to use only $\lambda^\top g$-minimal paths, it minimizes $\lambda^\top G$. The separating property of $\lambda$ then pins its externality vector to $B$, so $B$ is strictly implementable.
--
--   **Formalization Note** Feasibility of budget vectors is an abstract predicate here. In the source, $G(x^*)$ is feasible because $x^*$ respects its own externality vector.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 3.3, pp. 12-13 (choice of the separating λ and the final sentence)

import Mathlib

namespace CarbonPricingTraffic

/-- **Conclusion of the proof of Theorem 3.3** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 13). Let `λ ≥ 0` strictly separate the
budget `B` from the other feasible budgets: `λᵀB < λᵀB'` for every feasible `B' ≠ B`. Let `x*`
minimize `x ↦ λᵀG(x)` over the feasible flows `F`, let some `y ∈ F` respect `B`, and let `G(x*)`
be a feasible budget. Then `λᵀG(x*) ≤ λᵀB`, and therefore `G(x*) = B`. -/
theorem theorem_3_3_separation {X J : Type} [Fintype J] (F : Set X) (G : X → J → ℝ)
    (feasibleBudget : (J → ℝ) → Prop) (lam B : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hsep : ∀ B', feasibleBudget B' → B' ≠ B → ∑ j, lam j * B j < ∑ j, lam j * B' j)
    (xs y : X) (hxs : xs ∈ F) (hy : y ∈ F) (hyB : ∀ j, G y j ≤ B j)
    (hmin : ∀ x ∈ F, ∑ j, lam j * G xs j ≤ ∑ j, lam j * G x j)
    (hGfeas : feasibleBudget (G xs)) :
    ∑ j, lam j * G xs j ≤ ∑ j, lam j * B j ∧ G xs = B := by sorry

end CarbonPricingTraffic

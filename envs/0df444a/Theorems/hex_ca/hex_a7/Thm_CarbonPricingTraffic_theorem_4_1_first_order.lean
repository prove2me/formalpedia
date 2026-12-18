-- Prove2me | Theorems.hex_ca.hex_a7.Thm_CarbonPricingTraffic_theorem_4_1_first_order
-- name    : CarbonPricingTraffic.theorem_4_1_first_order
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T00:07:25.361995+00:00
-- url     : https://prove2.me/theorems/caa7f79f-c055-56da-8654-37524320e7bf
-- title:
--   Theorem 4.1 (proof): first-order optimality of the Lagrangian minimizer
-- statement:
--   Let $F\subseteq\mathbb R^P$ be convex and let $x^*\in F$ minimize a function $f$ (the Lagrangian $L(\lambda^*,\cdot)$) over $F$. Write
--   $$
--   \nabla f=\tau(x^*)+\sum_{j\in J}\lambda^*_j\,\alpha_j\,g_j(x^*),
--   $$
--   the gradient of $L(\lambda^*,\cdot)$ at $x^*$ obtained from $\nabla\Phi(x^*)=\tau(x^*)$ and $\nabla\Psi_j(x^*)=g_j(x^*)$. Suppose that for every $x\in F$ the map $t\mapsto f(x^*+t(x-x^*))$ has right derivative $\langle\nabla f,x-x^*\rangle$ at $t=0$. Then for all $x\in F$
--   $$
--   \langle\tau(x^*),x-x^*\rangle\ \ge\ -\sum_{j\in J}\lambda^*_j\,\langle\alpha_j\,g_j(x^*),x-x^*\rangle .
--   $$
--
--   This is the step in the forward direction of Theorem 4.1 (ii): since $x^*$ minimizes $L(\lambda^*,\cdot)$ over $F$, "we have $\langle\nabla_xL(\lambda^*,x^*),x-x^*\rangle\ge0$ for all $x\in F$. Expanding the definition of the Lagrangian ... we get" the displayed inequality.
--
--   **Formalization Note** The first-order condition is necessary for any minimizer over a convex set; convexity of $f$ is not needed for this direction.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.1 (ii), forward direction, p. 20

import Mathlib

namespace CarbonPricingTraffic

/-- **First-order optimality of the Lagrangian minimizer in the proof of Theorem 4.1 (ii)**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, p. 20). Let `F ⊆ ℝ^P` be convex, `x* ∈ F`, and let `x*` minimize
`f = L(λ*, ·)` over `F`. Suppose that for every `x ∈ F` the map `t ↦ f(x* + t (x - x*))` has right
derivative `⟨∇f, x - x*⟩` at `t = 0`, where `∇f = τ(x*) + ∑_j λ*_j α_j g_j(x*)` (using
`∇Φ(x*) = τ(x*)` and `∇Ψ_j(x*) = g_j(x*)`). Then for all `x ∈ F`
`⟨∇f, x - x*⟩ ≥ 0`, i.e. `⟨τ(x*), x - x*⟩ ≥ -∑_j λ*_j ⟨α_j g_j(x*), x - x*⟩`. -/
theorem theorem_4_1_first_order {P J : Type} [Fintype P] [Fintype J] (F : Set (P → ℝ))
    (hF : Convex ℝ F) (f : (P → ℝ) → ℝ) (τs : P → ℝ) (gs : J → P → ℝ) (lam α : J → ℝ)
    (xs : P → ℝ) (hxs : xs ∈ F) (hmin : ∀ x ∈ F, f xs ≤ f x)
    (hderiv : ∀ x ∈ F, HasDerivWithinAt (fun t : ℝ => f (xs + t • (x - xs)))
      ((τs + ∑ j, (lam j * α j) • gs j) ⬝ᵥ (x - xs)) (Set.Ici 0) 0) :
    ∀ x ∈ F, -∑ j, lam j * ((α j • gs j) ⬝ᵥ (x - xs)) ≤ τs ⬝ᵥ (x - xs) := by sorry

end CarbonPricingTraffic

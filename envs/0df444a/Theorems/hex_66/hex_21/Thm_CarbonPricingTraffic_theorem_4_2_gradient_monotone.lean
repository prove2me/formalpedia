-- Prove2me | Theorems.hex_66.hex_21.Thm_CarbonPricingTraffic_theorem_4_2_gradient_monotone
-- name    : CarbonPricingTraffic.theorem_4_2_gradient_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T23:20:49.637018+00:00
-- url     : https://prove2.me/theorems/66214333-07fc-512b-9689-7c792f1b22d7
-- title:
--   Theorem 4.2 (proof): convexity of $\Phi$ implies monotonicity of $\tau=\nabla\Phi$
-- statement:
--   Let $S\subseteq\mathbb R^P$ be convex, and let $\Phi:\mathbb R^P\to\mathbb R$ be convex on $S$. Let $\tau:\mathbb R^P\to\mathbb R^P$ be the gradient of $\Phi$ along feasible directions: for all $x,y\in S$, the function $t\mapsto\Phi(x+t(y-x))$ has right derivative $\langle\tau(x),y-x\rangle$ at $t=0$. Then for all $x,y\in S$:
--
--   1. (first-order characterization of convexity) $\Phi(y)\ge\Phi(x)+\langle\tau(x),y-x\rangle$;
--   2. (monotonicity of the gradient) $\langle\tau(x)-\tau(y),x-y\rangle\ge0$;
--   3. in particular
--   $$
--   \langle\tau(x),y-x\rangle\le\langle\tau(y),y-x\rangle .
--   $$
--
--   This is the step "Convexity of $\Phi$ implies monotonicity of $\tau$, and thus $\langle\tau(x),y-x\rangle\le\langle\tau(y),y-x\rangle\le D$" in the proof of Theorem 4.2. Here $\Phi$ is the potential of the travel time functions $\tau$, and $S$ is the set of feasible flows.
--
--   **Formalization Note** Only one-sided directional derivatives within $S$ are assumed, so the result also applies at boundary points of the polytope of feasible flows.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2, p. 24

import Mathlib

namespace CarbonPricingTraffic

/-- **Convexity of `Φ` implies monotonicity of `τ`** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, proof of Theorem 4.2, p. 24). Let `Φ` be
convex on a convex set `S ⊆ ℝ^P` and let `τ` be its gradient on `S` in the sense that for all
`x, y ∈ S` the map `t ↦ Φ(x + t (y - x))` has right derivative `⟨τ(x), y - x⟩` at `t = 0`. Then
1. `Φ(y) ≥ Φ(x) + ⟨τ(x), y - x⟩` (first-order characterization of convexity);
2. `⟨τ(x) - τ(y), x - y⟩ ≥ 0` (monotonicity of `τ`);
3. `⟨τ(x), y - x⟩ ≤ ⟨τ(y), y - x⟩`, the inequality used in the proof of Theorem 4.2. -/
theorem theorem_4_2_gradient_monotone {P : Type} [Fintype P] (Φ : (P → ℝ) → ℝ)
    (τ : (P → ℝ) → (P → ℝ)) (S : Set (P → ℝ)) (hΦ : ConvexOn ℝ S Φ)
    (hgrad : ∀ x ∈ S, ∀ y ∈ S,
      HasDerivWithinAt (fun t : ℝ => Φ (x + t • (y - x))) (τ x ⬝ᵥ (y - x)) (Set.Ici 0) 0) :
    (∀ x ∈ S, ∀ y ∈ S, Φ x + τ x ⬝ᵥ (y - x) ≤ Φ y) ∧
    (∀ x ∈ S, ∀ y ∈ S, 0 ≤ (τ x - τ y) ⬝ᵥ (x - y)) ∧
    (∀ x ∈ S, ∀ y ∈ S, τ x ⬝ᵥ (y - x) ≤ τ y ⬝ᵥ (y - x)) := by sorry

end CarbonPricingTraffic

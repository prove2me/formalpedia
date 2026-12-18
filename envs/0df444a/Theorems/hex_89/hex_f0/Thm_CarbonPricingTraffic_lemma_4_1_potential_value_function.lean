-- Prove2me | Theorems.hex_89.hex_f0.Thm_CarbonPricingTraffic_lemma_4_1_potential_value_function
-- name    : CarbonPricingTraffic.lemma_4_1_potential_value_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:00:46.570822+00:00
-- url     : https://prove2.me/theorems/89f0ed96-445a-5354-85e0-0b6683419411
-- title:
--   Value function of the priced potential game: concave, with the externality potential as supergradient
-- statement:
--   Consider a traffic network with a single externality class ($|J|=1$). Let the travel times $\tau$ have a convex potential $\Phi$ and the externality function $g$ (not necessarily constant) have a convex potential $\Psi$ on the set $F$ of feasible flows. For a price $\lambda\ge0$, let $\mathrm{WE}(\lambda)$ be the Wardrop equilibria for the priced cost $\tau+\lambda g$, and define the value function
--   $$
--   v(\lambda)=\min_{y\in F}\bigl(\Phi(y)+\lambda\,\Psi(y)\bigr).
--   $$
--   Then:
--
--   1. $v$ is concave on $[0,\infty)$.
--   2. For every $\lambda\ge0$ and $x\in\mathrm{WE}(\lambda)$, $v(\lambda)=\Phi(x)+\lambda\Psi(x)$, and $\Psi(x)$ is a supergradient of $v$ at $\lambda$:
--   $$
--   v(\mu)\le v(\lambda)+(\mu-\lambda)\,\Psi(x)\qquad\text{for all }\mu\ge0.
--   $$
--   3. If $\lambda>0$ and $v$ is differentiable at $\lambda$ with $v'(\lambda)=D$, then $\Psi(x)=D$ for every $x\in\mathrm{WE}(\lambda)$.
--
--   This places the monotonicity of the externality potential in a convex-duality picture: $\lambda\mapsto\Psi(x(\lambda))$ is a selection of the superdifferential of the concave function $v$, which explains both its monotonicity and its uniqueness away from the (countably many) kinks of $v$. For constant externalities $\Psi$ is the total externality $G$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and its proof (p. 25), Proposition 4.1 (p. 18); generalization to non-constant externalities with a convex potential

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Value function of the priced potential game for non-constant externalities** (generalization of
the exchange argument in the proof of Lemma 4.1 of Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, p. 25). Assume `|J| = 1`, `τ` has a convex potential
`Φ` and the externality function `g` has a convex potential `Ψ`. Let
`v(λ) = min_{y ∈ F} (Φ(y) + λ Ψ(y))`. Then
1. `v` is concave on `[0, ∞)`;
2. for `λ ≥ 0` and `x ∈ WE(λ)`: `v(λ) = Φ(x) + λ Ψ(x)` and `Ψ(x)` is a supergradient of `v` at `λ`,
   i.e. `v(μ) ≤ v(λ) + (μ - λ) Ψ(x)` for all `μ ≥ 0`;
3. if `λ > 0` and `v` is differentiable at `λ` with derivative `D`, then `Ψ(x) = D` for every
   `x ∈ WE(λ)`. -/
theorem lemma_4_1_potential_value_function (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) :
    let v : ℝ → ℝ := fun t => sInf ((fun y => Φ y + t * Ψ y) '' N.feasible)
    ConcaveOn ℝ (Set.Ici 0) v ∧
      (∀ t, 0 ≤ t → ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t),
        v t = Φ x + t * Ψ x ∧ ∀ μ, 0 ≤ μ → v μ ≤ v t + (μ - t) * Ψ x) ∧
      ∀ t, 0 < t → ∀ D, HasDerivAt v D t →
        ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x = D := by sorry

end CarbonPricingTraffic

-- Prove2me | Theorems.hex_84.hex_c3.Thm_CarbonPricingTraffic_lemma_4_1_value_function
-- name    : CarbonPricingTraffic.lemma_4_1_value_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:22:31.697564+00:00
-- url     : https://prove2.me/theorems/84c3871c-244d-5595-a993-206c79e7a3de
-- title:
--   Lemma 4.1 via the value function: $v(\lambda)=\min_F \Phi+\lambda G$ is concave, $G(x(\lambda))$ a supergradient
-- statement:
--   Assume a single externality class with constant externality factors $g_{i,p}\ge0$, so that $G(y)=\sum_{(i,p)}g_{i,p}y_{i,p}$, and travel times $\tau$ with a convex potential $\Phi$ on the feasible set $F$. Define the value function
--   $$
--   v(\lambda)=\inf_{y\in F}\ \bigl(\Phi(y)+\lambda\,G(y)\bigr),\qquad\lambda\ge0 .
--   $$
--   Then:
--
--   1. $v$ is concave on $[0,\infty)$;
--   2. $v$ is nondecreasing on $[0,\infty)$;
--   3. for every $\lambda\ge0$ and every Wardrop equilibrium $x\in\mathrm{WE}(\lambda)$, the infimum is attained at $x$, $v(\lambda)=\Phi(x)+\lambda G(x)$, and $G(x)$ is a supergradient of $v$ at $\lambda$:
--   $$
--   v(\mu)\le v(\lambda)+(\mu-\lambda)\,G(x)\qquad\text{for all }\mu\ge0 .
--   $$
--
--   Supergradients of a concave function are nonincreasing in the point of evaluation. This gives a convex-analytic reading of Lemma 4.1: the total externality $G(x(\lambda))$ of the equilibria is a selection of the superdifferential of the concave value function $v$, and therefore nonincreasing in the price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and its proof, p. 25, with Proposition 4.1, p. 18 (value-function reformulation)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **The value function behind Lemma 4.1** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1 and its proof, p. 25, via Proposition 4.1).
Assume `|J| = 1`, `τ` has a convex potential `Φ` and the externality factors `g_{i,p} ≥ 0` are
constant. Let `v(λ) = inf_{y ∈ F} Φ(y) + λ G(y)`. Then `v` is concave and nondecreasing on
`ℝ_{≥0}`, and for every `λ ≥ 0` and `x ∈ WE(λ)`: `v(λ) = Φ(x) + λ G(x)` and `G(x)` is a
supergradient of `v` at `λ`, i.e. `v(μ) ≤ v(λ) + (μ - λ) G(x)` for all `μ ≥ 0`. -/
theorem lemma_4_1_value_function (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    let v : ℝ → ℝ := fun t => sInf ((fun y => Φ y + t * N.G1 g0 y) '' N.feasible)
    ConcaveOn ℝ (Set.Ici 0) v ∧ MonotoneOn v (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t,
        v t = Φ x + t * N.G1 g0 x ∧ ∀ μ, 0 ≤ μ → v μ ≤ v t + (μ - t) * N.G1 g0 x := by sorry

end CarbonPricingTraffic

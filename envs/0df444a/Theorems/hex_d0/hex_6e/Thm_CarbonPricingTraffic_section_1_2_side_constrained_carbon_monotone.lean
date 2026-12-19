-- Prove2me | Theorems.hex_d0.hex_6e.Thm_CarbonPricingTraffic_section_1_2_side_constrained_carbon_monotone
-- name    : CarbonPricingTraffic.section_1_2_side_constrained_carbon_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:11:51.115411+00:00
-- url     : https://prove2.me/theorems/d06e3c46-5d80-5172-b963-6d7c6064733d
-- title:
--   Lemma 4.1 under side constraints: carbon prices still lower emissions
-- statement:
--   Lemma 4.1 (p. 25) shows that, with a single constant externality, raising the price never increases the total externality of Wardrop equilibria. Real networks also carry hard side constraints, for example edge capacities as in the side-constrained traffic equilibria of Larsson and Patriksson (cited in Section 1.2, p. 8). This theorem shows that the monotonicity of Lemma 4.1 survives any such constraints.
--
--   **Setting.** Let $K$ be any set of admissible flows. Typically $K$ is the set of feasible flows respecting edge capacities, $x_e\le C_e$, but $K$ is completely arbitrary here. Let the travel times $\tau$ be monotone on $K$:
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad\text{for }x,y\in K .$$
--   Let $g_{i,p}$ be a constant externality with total $G(x)=\sum_{(i,p)}g_{i,p}x_{i,p}$. Call $x\in K$ a *$K$-constrained equilibrium at price $\lambda$* if
--   $$\langle\tau(x)+\lambda g,\,x\rangle\le\langle\tau(x)+\lambda g,\,y\rangle\qquad\text{for all }y\in K .$$
--
--   **Statement.** Let $x^1$ and $x^2$ be $K$-constrained equilibria at prices $\lambda_1$ and $\lambda_2$. Then
--
--   1. $$(\lambda_2-\lambda_1)\bigl(G(x^2)-G(x^1)\bigr)\le-\bigl\langle\tau(x^2)-\tau(x^1),\,x^2-x^1\bigr\rangle\le0 ;$$
--   2. in particular, if $\lambda_1<\lambda_2$ then $G(x^2)\le G(x^1)$.
--
--   So a carbon price keeps its monotone effect on emissions when the network also has capacity constraints, which are enforced by queueing delays or tolls. The same holds for any other side constraints, such as a cordon cap. No potential, continuity or convexity of $K$ is needed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25; Section 1.2 (Related work), p. 8: Larsson and Patriksson [37] (side constrained traffic equilibria)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Lemma 4.1 under side constraints** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing
in Traffic Networks, arXiv:2508.09280v2, Lemma 4.1, p. 25 — total externality nonincreasing in the
price — combined with side-constrained traffic equilibria of Larsson and Patriksson, Section 1.2,
p. 8). Let `K` be any set of admissible flows (e.g. the feasible flows respecting edge capacities),
let `τ` be monotone on `K`, `g` a constant single externality, and call `x ∈ K` a `K`-constrained
equilibrium at carbon price `λ` if `⟨τ(x) + λg, x⟩ ≤ ⟨τ(x) + λg, y⟩` for all `y ∈ K`. If `x₁` and
`x₂` are `K`-constrained equilibria at prices `λ₁` and `λ₂`, then
1. `(λ₂ − λ₁)(G(x₂) − G(x₁)) ≤ −⟨τ(x₂) − τ(x₁), x₂ − x₁⟩ ≤ 0`;
2. in particular, if `λ₁ < λ₂` then `G(x₂) ≤ G(x₁)`: raising the carbon price never increases total
   emissions, even when capacity (or any other) side constraints are imposed. -/
theorem section_1_2_side_constrained_carbon_monotone (N : Inst) (K : Set N.Flow)
    (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ K, ∀ y ∈ K, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (l₁ l₂ : ℝ) (x₁ x₂ : N.Flow) (h₁ : x₁ ∈ K) (h₂ : x₂ ∈ K)
    (hv₁ : ∀ y ∈ K, ∑ ip, (τ x₁ ip + l₁ * g0 ip) * x₁ ip ≤ ∑ ip, (τ x₁ ip + l₁ * g0 ip) * y ip)
    (hv₂ : ∀ y ∈ K, ∑ ip, (τ x₂ ip + l₂ * g0 ip) * x₂ ip ≤ ∑ ip, (τ x₂ ip + l₂ * g0 ip) * y ip) :
    (l₂ - l₁) * (N.G1 g0 x₂ - N.G1 g0 x₁) ≤ -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ∧
    -∑ ip, (τ x₂ ip - τ x₁ ip) * (x₂ ip - x₁ ip) ≤ 0 ∧
    (l₁ < l₂ → N.G1 g0 x₂ ≤ N.G1 g0 x₁) := by sorry

end CarbonPricingTraffic

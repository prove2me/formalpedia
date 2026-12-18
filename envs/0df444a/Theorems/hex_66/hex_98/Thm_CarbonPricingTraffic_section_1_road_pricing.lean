-- Prove2me | Theorems.hex_66.hex_98.Thm_CarbonPricingTraffic_section_1_road_pricing
-- name    : CarbonPricingTraffic.section_1_road_pricing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:52:32.316155+00:00
-- url     : https://prove2.me/theorems/6698d000-7d30-58db-8d3d-fbb64087165b
-- title:
--   Road pricing for heterogeneous players: tolls enforce $u$ iff $u$ solves an LP
-- statement:
--   The introduction observes that road pricing for heterogeneous players is a special case of the model: take one externality class per edge, $J=E$, and set $g_{i,p,e}\equiv\alpha_i$ if $e\in p$ and $g_{i,p,e}\equiv0$ otherwise. Here $\alpha_i\ge0$ is the time–money trade-off of commodity $i$. A price vector $\lambda=\theta\in\mathbb R^E_{\ge0}$ then acts as a vector of edge tolls, and the perceived cost of path $p$ for commodity $i$ is $\tau_{i,p}(x)+\alpha_i\sum_{e\in p}\theta_e$.
--
--   Applying Theorem 3.1 in this setting gives the following characterization. Let $u$ be a feasible flow. Then there are tolls $\theta\ge0$ such that $u$ is a Wardrop equilibrium for the costs
--   $$
--   \tau_{i,p}(x)+\alpha_i\sum_{e\in p}\theta_e
--   $$
--   if and only if $u$ solves the linear program
--   $$
--   \min_{x\in F}\ \sum_{(i,p)}\tau_{i,p}(u)\,x_{i,p}\qquad\text{s.t.}\quad \sum_{(i,p):\,e\in p}\alpha_i\,x_{i,p}\le\sum_{(i,p):\,e\in p}\alpha_i\,u_{i,p}\quad\text{for all }e\in E .
--   $$
--
--   This recovers, within the paper's framework, the known LP characterization of flows enforceable by tolls for heterogeneous users (Fleischer et al.; Karakostas and Kolliopoulos; Yang and Huang).
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ('Road pricing' application), with Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Road pricing for heterogeneous players as a special case** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, "Road pricing",
combined with Theorem 3.1, p. 10). Let `E` be a finite set of edges, `uses (i,p) e` say that path `p`
of commodity `i` uses `e`, and `α_i ≥ 0` the time–money trade-off of commodity `i`. A feasible flow
`u` can be enforced by nonnegative edge tolls `θ_e`, i.e. `u` is a Wardrop equilibrium for the costs
`τ_{i,p}(x) + α_i ∑_{e ∈ p} θ_e`, if and only if `u` minimizes `∑ τ_{i,p}(u) x_{i,p}` over all
feasible `x` whose `α`-weighted edge loads do not exceed those of `u`. -/
theorem section_1_road_pricing (N : Inst) {E : Type} [Fintype E] (uses : N.Path → E → Prop)
    [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ) (τ : N.Flow → N.Flow) (u : N.Flow)
    (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible,
      (∀ e, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * u ip) →
      ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip := by sorry

end CarbonPricingTraffic

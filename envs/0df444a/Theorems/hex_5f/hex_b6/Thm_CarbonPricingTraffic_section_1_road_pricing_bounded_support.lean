-- Prove2me | Theorems.hex_5f.hex_b6.Thm_CarbonPricingTraffic_section_1_road_pricing_bounded_support
-- name    : CarbonPricingTraffic.section_1_road_pricing_bounded_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:01:13.28631+00:00
-- url     : https://prove2.me/theorems/5fb6b23a-093c-55e1-a69e-2329a3765c5c
-- title:
--   Road pricing with bounded support: tolls on $T$ enforce $u$ iff $u$ solves the $T$-restricted LP
-- statement:
--   This theorem is the paper's *road pricing with bounded support* application, characterized through Theorem 3.1. It covers the setting studied by Harks et al., Hoefer et al. and Verhoef, in which only a prescribed subset of the edges may carry a toll.
--
--   Let $E$ be a finite edge set and let $T\subseteq E$ be the set of *tollable* edges. Commodity $i$ has demand $d_i$ and a time–money trade-off $\alpha_i$. A toll vector $\theta\in\mathbb R^E_{\ge0}$ is *supported on $T$* if $\theta_e=0$ for every $e\notin T$. Under $\theta$, a player of commodity $i$ on path $p$ incurs the cost
--   $$
--   \tau_{i,p}(x)+\alpha_i\sum_{e\in p}\theta_e .
--   $$
--   In the paper's model this is the externality class set $J=T$ with $g_{i,p,e}\equiv\alpha_i$ if $e\in p\cap T$ and $0$ otherwise.
--
--   For a feasible flow $u$ (nonnegative and meeting every demand), the following are equivalent:
--
--   1. some nonnegative toll vector supported on $T$ makes $u$ a Wardrop equilibrium;
--   2. for every feasible flow $x$ with
--   $$
--   \sum_{(i,p):\,e\in p}\alpha_i\,x_{i,p}\;\le\;\sum_{(i,p):\,e\in p}\alpha_i\,u_{i,p}\qquad\text{for all } e\in T,
--   $$
--   we have $\sum_{i,p}\tau_{i,p}(u)\,u_{i,p}\le\sum_{i,p}\tau_{i,p}(u)\,x_{i,p}$.
--
--   In words, $u$ can be enforced by tolls on $T$ exactly when it solves the linear program that minimizes travel time, with costs frozen at $u$, subject to load constraints on the tollable edges only. Edges outside $T$ impose no constraint. For $T=E$ this is the full road-pricing characterization of Cole et al., Fleischer et al., Karakostas–Kolliopoulos and Yang–Huang. For $T=\emptyset$ it says that $u$ is enforceable without tolls exactly when it is already a Wardrop equilibrium of the travel times.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ("Road pricing with bounded support": J = T, g_{i,p,e} = alpha_i if e in p ∩ T), with Theorem 3.1, p. 10

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Road pricing with bounded support as a special case** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, "Road pricing with
bounded support", combined with Theorem 3.1, p. 10). Let `E` be a finite set of edges, `T ⊆ E` the
edges on which tolls may be levied, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, and
`α_i` the time–money trade-off of commodity `i`. A feasible flow `u` can be enforced by nonnegative
tolls `θ` supported on `T` (`θ_e = 0` for `e ∉ T`), i.e. `u` is a Wardrop equilibrium for the costs
`τ_{i,p}(x) + α_i ∑_{e ∈ p} θ_e`, if and only if `u` minimizes `∑ τ_{i,p}(u) x_{i,p}` over all
feasible `x` whose `α`-weighted loads on the tollable edges `e ∈ T` do not exceed those of `u`. -/
theorem section_1_road_pricing_bounded_support (N : Inst) {E : Type} [Fintype E] [DecidableEq E]
    (T : Finset E) (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (α : N.I → ℝ)
    (τ : N.Flow → N.Flow) (u : N.Flow) (hu : u ∈ N.feasible) :
    (∃ θ : E → ℝ, (∀ e, 0 ≤ θ e) ∧ (∀ e, e ∉ T → θ e = 0) ∧
      N.IsWardrop (fun x ip => τ x ip + α ip.1 * ∑ e ∈ Finset.univ.filter (uses ip), θ e) u) ↔
    ∀ x ∈ N.feasible,
      (∀ e ∈ T, ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * x ip ≤
        ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), α ip.1 * u ip) →
      ∑ ip, τ u ip * u ip ≤ ∑ ip, τ u ip * x ip := by sorry

end CarbonPricingTraffic

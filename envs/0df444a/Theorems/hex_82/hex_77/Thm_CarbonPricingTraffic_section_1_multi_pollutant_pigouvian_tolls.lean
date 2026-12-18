-- Prove2me | Theorems.hex_82.hex_77.Thm_CarbonPricingTraffic_section_1_multi_pollutant_pigouvian_tolls
-- name    : CarbonPricingTraffic.section_1_multi_pollutant_pigouvian_tolls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:24:13.784722+00:00
-- url     : https://prove2.me/theorems/82776e50-9e7d-5c41-b7c7-181f6c93618f
-- title:
--   Marginal-cost tolls plus separate Pigouvian pollutant prices implement the social optimum
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a differentiable travel-time function $t_e$ with derivative $t_e'$, and path $p$ of commodity $i$ has travel time $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$, where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Let $J$ be a finite set of pollutants (CO$_2$, particulate matter, black carbon, nitrogen oxides, ...). Pollutant $j$ has constant emission factors $g_{i,p,j}$, total emission $G_j(x)=\sum_{i,p}g_{i,p,j}x_{i,p}$ and social cost $\sigma_j$. Suppose $x^*\in F$ minimizes the social cost
--   $$S(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}+\sum_{j\in J}\sigma_j\,G_j(x)$$
--   over $F$, and let $\theta_e=x^*_e\,t'_e(x^*_e)$ be the marginal-cost tolls. Then $x^*\in\mathrm{WE}(\sigma)$ for the tolled travel times $\tau_{i,p}+\sum_{e\in p}\theta_e$. In other words, $x^*$ is a Wardrop equilibrium for the costs
--   $$\tau_{i,p}(x)+\sum_{e\in p}\theta_e+\sum_{j\in J}\sigma_j\,g_{i,p,j}.$$
--
--   This is the multi-pollutant extension of the carbon-pricing setting described in Section 1 ("Pricing multiple pollutants"). Each pollutant priced at its own social cost, together with congestion tolls, enforces the social optimum. No convexity is assumed.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4 ("Pricing multiple pollutants"); Section 1.2, p. 8 (Beckmann et al. marginal-cost tolls; Pigou, Knight)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pigouvian pricing of multiple pollutants** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1, p. 4, "Pricing multiple pollutants: ...
a straightforward generalization of the carbon pricing setting with `|J| > 1` allows introducing
separate prices for the emission of these exhausts", combined with the marginal-cost tolls of
Beckmann et al., Section 1.2, p. 8). Let `E` be a finite set of edges, `uses (i,p) e` say that path
`p` of commodity `i` uses `e`, let every edge have a differentiable separable travel time `t_e` with
derivative `t'_e`, `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`, and let `J` be a finite set of pollutants with
constant emission factors `g_{i,p,j}` and social costs `σ_j`. If `x* ∈ F` minimizes the social cost
`∑_{(i,p)} τ_{i,p}(x) x_{i,p} + ∑_j σ_j G_j(x)` over `F`, then with the marginal-cost tolls
`θ_e = x*_e t'_e(x*_e)` the flow `x*` is a Wardrop equilibrium of the tolled travel times
`τ_{i,p} + ∑_{e ∈ p} θ_e` under the pollutant price vector `σ`, i.e. `x* ∈ WE(σ)`. -/
theorem section_1_multi_pollutant_pigouvian_tolls (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) {J : Type} [Fintype J] (g0 : J → N.Path → ℝ)
    (σ : J → ℝ) (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j xs ≤
      ∑ ip, τ y ip * y ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j y) →
      xs ∈ N.WE (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e) (Inst.constExt g0) σ := by sorry

end CarbonPricingTraffic

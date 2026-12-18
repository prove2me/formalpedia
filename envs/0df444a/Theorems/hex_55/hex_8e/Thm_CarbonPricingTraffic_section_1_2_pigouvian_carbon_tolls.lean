-- Prove2me | Theorems.hex_55.hex_8e.Thm_CarbonPricingTraffic_section_1_2_pigouvian_carbon_tolls
-- name    : CarbonPricingTraffic.section_1_2_pigouvian_carbon_tolls
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:36:06.234436+00:00
-- url     : https://prove2.me/theorems/558edc25-5918-528a-9cc2-2db061888cf3
-- title:
--   Marginal-cost tolls plus a Pigouvian carbon price implement the social optimum
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a differentiable travel-time function $t_e$ with derivative $t_e'$, and path $p$ of commodity $i$ has travel time
--   $$\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e),\qquad x_e=\sum_{(i,p):\,e\in p}x_{i,p}.$$
--   A unit of flow of commodity $i$ on path $p$ emits $g^0_{i,p}$, and $\sigma\in\mathbb R$ is the social cost of carbon. Suppose a feasible flow $x^*$ minimizes the **carbon-inclusive social cost**
--   $$S(x)=\sum_{e\in E}x_e\,t_e(x_e)+\sigma\sum_{i,p}g^0_{i,p}x_{i,p}$$
--   over $F$. Define the marginal-cost tolls $\theta_e=x^*_e\,t'_e(x^*_e)$. Then $x^*$ is a Wardrop equilibrium for the costs
--   $$\tau_{i,p}(x)+\sum_{e\in p}\theta_e+\sigma\,g^0_{i,p}.$$
--   In words, Beckmann's marginal-cost tolls combined with a **Pigouvian carbon price equal to the social cost of carbon** enforce the social optimum.
--
--   Section 1.2 recalls Pigou and Knight, and Beckmann et al.'s result that charging the difference between marginal social and marginal private costs imposes the system-optimal flow. This statement adds the carbon externality of the paper's carbon-pricing application. Congestion is internalized by the tolls and emissions by the carbon price, and together they implement the optimum of travel time plus the monetized emissions. No convexity is assumed: the conclusion is a first-order condition at any minimizer.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Pigou, Knight; Beckmann et al. marginal-cost tolls) and the carbon-pricing application, p. 4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Marginal-cost tolls plus a Pigouvian carbon price implement the carbon-inclusive social
optimum** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Section 1.2, p. 8: Pigou and Knight; Beckmann et al. "showed that charging the
difference between marginal social costs and marginal costs imposes the system-optimal flow in the
equilibrium"; with the carbon-pricing application, p. 4). Edges `e ∈ E` have differentiable travel
times `t_e` with derivative `t'_e`, path travel times are `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`, and a
unit of flow on path `p` emits `g0(i,p)`; the social cost of carbon is `σ`. If `x*` minimizes the
social cost `∑_e x_e t_e(x_e) + σ ∑ g0(i,p) x_{i,p}` over `F`, then `x*` is a Wardrop equilibrium for
the costs `τ_{i,p}(x) + ∑_{e ∈ p} θ_e + σ g0(i,p)` with the marginal-cost tolls
`θ_e = x*_e t'_e(x*_e)`, i.e. tolls together with the carbon price `σ` enforce `x*`. -/
theorem section_1_2_pigouvian_carbon_tolls (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (g0 : N.Path → ℝ) (σ : ℝ) (xs : N.Flow)
    (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + σ * N.G1 g0 xs ≤
      ∑ ip, τ y ip * y ip + σ * N.G1 g0 y) →
      N.IsWardrop (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e + σ * g0 ip) xs := by sorry

end CarbonPricingTraffic

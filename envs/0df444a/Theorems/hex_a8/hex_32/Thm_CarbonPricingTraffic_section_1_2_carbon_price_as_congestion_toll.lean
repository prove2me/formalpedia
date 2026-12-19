-- Prove2me | Theorems.hex_a8.hex_32.Thm_CarbonPricingTraffic_section_1_2_carbon_price_as_congestion_toll
-- name    : CarbonPricingTraffic.section_1_2_carbon_price_as_congestion_toll
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:00:24.551906+00:00
-- url     : https://prove2.me/theorems/a832930e-7cde-5f67-a265-41970f8822f7
-- title:
--   A carbon price is a perfect congestion toll when emissions are proportional to marginal-cost tolls
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a differentiable travel-time function $t_e$ with derivative $t'_e$ and a constant emission factor $g_e$. Paths have travel times $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$ and emissions $g_{i,p}=\sum_{e\in p}g_e$, where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Let $x^*\in F$ be a **system optimum**, i.e. a feasible flow minimizing the total travel time $\sum_{i,p}\tau_{i,p}(x)x_{i,p}$, and let $\theta_e=x^*_e\,t'_e(x^*_e)$ be its marginal-cost tolls. If for some $\sigma$
--   $$\theta_e=\sigma\,g_e\qquad\text{for every edge }e,$$
--   then $x^*\in\mathrm{WE}(\sigma)$: the **uniform carbon price** $\sigma$ alone implements the travel-time-optimal flow.
--
--   When emissions happen to be proportional to the congestion externality at the optimum, a carbon price is a perfect congestion toll. More generally, a carbon price reduces total travel time when emissions are concentrated on the congested, overused roads. This is the mechanism behind the double dividend observed for the Anaheim network in Section 6.2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Beckmann et al. marginal-cost tolls); carbon pricing with edge emission factors, Section 1, p. 4; Section 6.2, p. 37 (carbon price lowering total travel time in Anaheim)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **A carbon price alone implements the system optimum when emissions are proportional to the
marginal-cost tolls** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2: the marginal-cost tolls of Beckmann et al., Section 1.2, p. 8, the carbon-pricing
model with edge emission factors, Section 1, p. 4, and the observation of Section 6.2, p. 37, that a
carbon price can lower total travel time). Let `E` be a finite set of edges, `uses (i,p) e` say that
path `p` of commodity `i` uses `e`, let every edge have a differentiable separable travel time `t_e`
with derivative `t'_e`, `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`, and let `g_e` be edge emission factors with
path emissions `g_{i,p} = ∑_{e ∈ p} g_e`. Let `x*` be a system optimum (it minimizes the total travel
time over `F`) and `θ_e = x*_e t'_e(x*_e)` its marginal-cost tolls. If `θ_e = σ g_e` for every edge,
then `x* ∈ WE(σ)`: the uniform carbon price `σ` implements the travel-time-optimal flow. -/
theorem section_1_2_carbon_price_as_congestion_toll (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (ge : E → ℝ) (σ : ℝ) (xs : N.Flow)
    (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    (∀ e, θ e = σ * ge e) →
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip ≤ ∑ ip, τ y ip * y ip) →
      xs ∈ N.WE1 τ (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e) σ := by sorry

end CarbonPricingTraffic

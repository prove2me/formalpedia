-- Prove2me | Theorems.hex_7f.hex_7b.Thm_CarbonPricingTraffic_section_1_2_pigouvian_congestion_emissions
-- name    : CarbonPricingTraffic.section_1_2_pigouvian_congestion_emissions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:14:57.741439+00:00
-- url     : https://prove2.me/theorems/7f7b480c-5a11-56d8-9f0f-e575e7fed4d9
-- title:
--   Pigouvian pricing with congestion-dependent emissions
-- statement:
--   Vehicle emissions typically depend on traffic conditions. Consider a network with a finite edge set $E$ in which edge $e$ has a differentiable travel time $t_e$ and a differentiable **emission rate per vehicle** $q_e$, both functions of the edge load $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Paths have travel times and emissions
--   $$\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e),\qquad g_{i,p}(x)=\sum_{e\in p}q_e(x_e).$$
--   Let $\sigma$ be the carbon price, and suppose $x^*\in F$ minimizes the social cost
--   $$S(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}+\sigma\sum_{i,p}g_{i,p}(x)\,x_{i,p}.$$
--   Define the tolls
--   $$\theta_e=x^*_e\bigl(t'_e(x^*_e)+\sigma\,q'_e(x^*_e)\bigr).$$
--   Then $x^*$ is a Wardrop equilibrium for the costs
--   $$\tau_{i,p}(x)+\sum_{e\in p}\theta_e+\sigma\,g_{i,p}(x),$$
--   i.e. $x^*\in\mathrm{WE}(\sigma)$ for the tolled travel times $\tau+\theta$ and the emission externality $g$.
--
--   When emission rates depend on congestion, the carbon price on actual emissions is not enough. Each driver must also pay for the extra delay and the **extra emissions** they cause for everyone else on the edge, the marginal emission externality $\sigma\,x_e q'_e(x_e)$. With constant emission rates ($q'_e=0$) this reduces to marginal-cost tolls plus a Pigouvian carbon price.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Beckmann et al. marginal-cost tolls; Pigou, Knight); load-dependent externalities g_e(x_e), Section 2, p. 9, and Figure 6, p. 39

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pigouvian pricing with congestion-dependent emissions** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: the marginal-cost tolls of Beckmann et
al. recalled in Section 1.2, p. 8, combined with the load-dependent edge externalities `g_e(x_e)` of
the model, Section 2, p. 9, and Figure 6, p. 39, "edges labelled as `τ_e(x_e) + λ · g_e(x_e)`"). Let
`E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity `i` uses `e`, and let
every edge have a differentiable travel time `t_e` and a differentiable emission rate per vehicle
`q_e` (derivatives `t'_e`, `q'_e`), so `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` and
`g_{i,p}(x) = ∑_{e ∈ p} q_e(x_e)`. If `x* ∈ F` minimizes the social cost
`⟨τ(x), x⟩ + σ ⟨g(x), x⟩` (travel time plus monetized emissions), then with the tolls
`θ_e = x*_e (t'_e(x*_e) + σ q'_e(x*_e))` (congestion externality plus marginal emission externality)
the flow `x*` is a Wardrop equilibrium of the tolled travel times `τ + θ` under the carbon price `σ`
on the emissions `g`, i.e. `x* ∈ WE(σ)`. -/
theorem section_1_2_pigouvian_congestion_emissions (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' q q' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (hq : ∀ e z, HasDerivAt (q e) (q' e z) z) (σ : ℝ)
    (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let g : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), q e (load x e)
    let θ : E → ℝ := fun e => load xs e * (t' e (load xs e) + σ * q' e (load xs e))
    (∀ y ∈ N.feasible, ∑ ip, τ xs ip * xs ip + σ * ∑ ip, g xs ip * xs ip ≤
      ∑ ip, τ y ip * y ip + σ * ∑ ip, g y ip * y ip) →
      xs ∈ N.WE (fun x ip => τ x ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e)
        (fun (_ : Unit) => g) (fun _ => σ) := by sorry

end CarbonPricingTraffic

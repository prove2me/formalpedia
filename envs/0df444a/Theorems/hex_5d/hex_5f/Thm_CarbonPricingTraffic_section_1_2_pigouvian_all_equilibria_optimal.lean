-- Prove2me | Theorems.hex_5d.hex_5f.Thm_CarbonPricingTraffic_section_1_2_pigouvian_all_equilibria_optimal
-- name    : CarbonPricingTraffic.section_1_2_pigouvian_all_equilibria_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T14:18:06.962842+00:00
-- url     : https://prove2.me/theorems/5d5fbe0d-875d-5cf8-a4b6-1aefc00fc562
-- title:
--   Pigouvian tolls and carbon price make every equilibrium socially optimal
-- statement:
--   Consider a network with a finite edge set $E$. Edge $e$ has a differentiable, **strictly increasing** travel-time function $t_e$ with derivative $t'_e$, and a constant emission factor $g_e$. Paths have travel times $\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e)$ and emissions $g_{i,p}=\sum_{e\in p}g_e$, where $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$. Let $\sigma$ be the carbon price, and define the carbon-inclusive social cost
--   $$S(x)=\sum_{i,p}\tau_{i,p}(x)\,x_{i,p}+\sigma\sum_{i,p}g_{i,p}x_{i,p}.$$
--   Let $x^*\in F$ minimize $S$, and let $\theta_e=x^*_e\,t'_e(x^*_e)$ be the marginal-cost tolls. Then **every** Wardrop equilibrium $x$ for the Pigouvian costs
--   $$\tau_{i,p}(x)+\sum_{e\in p}\theta_e+\sigma\,g_{i,p}$$
--   satisfies:
--
--   1. $x_e=x^*_e$ for every edge $e$, i.e. it has the optimal edge loads;
--   2. $S(x)=S(x^*)$, i.e. it is itself socially optimal.
--
--   Beckmann's marginal-cost tolls together with a Pigouvian carbon price therefore enforce the optimum in the strong sense: the optimum is the only equilibrium outcome, up to the path decomposition of the edge loads.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8 (Beckmann et al. marginal-cost tolls); carbon pricing on edge emissions, Section 1, p. 4; uniqueness of equilibrium edge loads, proof of Theorem 5.2, p. 32

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pigouvian pricing makes every equilibrium optimal** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: the marginal-cost tolls of Beckmann et al.,
Section 1.2, p. 8, with a carbon price on edge emissions, Section 1, p. 4, and the uniqueness of
equilibrium edge loads used in the proof of Theorem 5.2, p. 32). Let `E` be a finite set of edges,
`uses (i,p) e` say that path `p` of commodity `i` uses `e`, let every edge have a differentiable,
strictly increasing travel time `t_e` with derivative `t'_e`, and let `g_e` be edge emission factors.
Write `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)`, `g_{i,p} = ∑_{e ∈ p} g_e` and
`S(x) = ⟨τ(x), x⟩ + σ G(x)`. Let `x* ∈ F` minimize `S` and `θ_e = x*_e t'_e(x*_e)`. Then every Wardrop
equilibrium `x` of the Pigouvian costs `τ_{i,p} + ∑_{e ∈ p} θ_e + σ g_{i,p}` has the same edge loads
as `x*` and is itself socially optimal: `S(x) = S(x*)`. -/
theorem section_1_2_pigouvian_all_equilibria_optimal (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (t t' : E → ℝ → ℝ)
    (ht : ∀ e z, HasDerivAt (t e) (t' e z) z) (hmono : ∀ e, StrictMono (t e)) (ge : E → ℝ)
    (σ : ℝ) (xs : N.Flow) (hxs : xs ∈ N.feasible) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip => ∑ e ∈ Finset.univ.filter (uses ip), t e (load x e)
    let θ : E → ℝ := fun e => load xs e * t' e (load xs e)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    let S : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip + σ * N.G1 g0 x
    (∀ y ∈ N.feasible, S xs ≤ S y) →
      ∀ x : N.Flow, N.IsWardrop (fun z ip => τ z ip + ∑ e ∈ Finset.univ.filter (uses ip), θ e +
        σ * g0 ip) x → (∀ e, load x e = load xs e) ∧ S x = S xs := by sorry

end CarbonPricingTraffic

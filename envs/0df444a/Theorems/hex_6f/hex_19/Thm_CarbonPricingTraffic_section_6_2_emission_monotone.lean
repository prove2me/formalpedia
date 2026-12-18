-- Prove2me | Theorems.hex_6f.hex_19.Thm_CarbonPricingTraffic_section_6_2_emission_monotone
-- name    : CarbonPricingTraffic.section_6_2_emission_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:07:28.133012+00:00
-- url     : https://prove2.me/theorems/6f197a1b-66fd-52e7-a877-28fe6506c671
-- title:
--   Carbon pricing: total edge emission $\sum_e g_e x_e$ is nonincreasing in the price
-- statement:
--   This is the carbon-pricing setting of the computational study (Section 6).
--
--   Let $E$ be the finite edge set of the network. Each edge $e$ has a constant CO$_2$ emission factor $g_e\ge0$, and a unit of flow on path $p$ of commodity $i$ emits
--   $$
--   g_{i,p}=\sum_{e\in p}g_e .
--   $$
--   For a flow $x$ write $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$ for the load of edge $e$. Assume the travel times $\tau$ admit a convex potential on the feasible set; the BPR functions used in the study do. Let $0\le\lambda_1<\lambda_2$ be carbon prices, and let $x^1\in\mathrm{WE}(\lambda_1)$ and $x^2\in\mathrm{WE}(\lambda_2)$ be Wardrop equilibria for the costs $\tau_{i,p}+\lambda g_{i,p}$. Then the total emission does not increase:
--   $$
--   \sum_{e\in E}g_e\,x^2_e\ \le\ \sum_{e\in E}g_e\,x^1_e .
--   $$
--
--   Section 6.2 states this as the observed monotone decrease of total emission, "as guaranteed by Lemma 4.1". The edge-based emission $\sum_eg_ex_e$ coincides with the path-based total externality $G(x)=\sum_{i,p}g_{i,p}x_{i,p}$ of the model.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6 (p. 35, edge emission factors) and Section 6.2 (p. 36, monotone total emission by Lemma 4.1)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Carbon pricing: monotone total emission** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6, p. 35, and Section 6.2, p. 36).
Let `E` be a finite set of edges, `uses (i,p) e` say that path `p` of commodity `i` uses edge `e`,
and let every edge carry a constant CO₂ emission factor `g_e ≥ 0`, inducing the path factors
`g_{i,p} = ∑_{e ∈ p} g_e`. If `τ` has a convex potential, then for carbon prices `0 ≤ λ₁ < λ₂` and
Wardrop equilibria `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)`, the total emission `∑_e g_e · x_e`, with edge loads
`x_e = ∑_{(i,p) uses e} x_{i,p}`, does not increase. -/
theorem section_6_2_emission_monotone (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) {E : Type} [Fintype E] (uses : N.Path → E → Prop)
    [∀ ip e, Decidable (uses ip e)] (ge : E → ℝ) (hge : ∀ e, 0 ≤ ge e)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e) t₁)
    (hx₂ : x₂ ∈ N.WE1 τ (fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e) t₂) :
    ∑ e, ge e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x₂ ip ≤
      ∑ e, ge e * ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x₁ ip := by sorry

end CarbonPricingTraffic

-- Prove2me | Theorems.hex_be.hex_0d.Thm_CarbonPricingTraffic_section_6_1_bpr_carbon_poa
-- name    : CarbonPricingTraffic.section_6_1_bpr_carbon_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:31:07.851825+00:00
-- url     : https://prove2.me/theorems/be0dd84b-9ef9-57a8-a939-8d8a0ae24c5b
-- title:
--   BPR networks: carbon pricing at the social cost of carbon is within $\approx 2.151$ of the optimum
-- statement:
--   The computational study (Section 6.1, equation (15)) uses the Bureau of Public Roads travel times $t_e(z)=A_e\bigl(1+B_e(z/C_e)^4\bigr)$, with $A_e,B_e\ge0$ and capacity $C_e>0$, and assigns each edge an emission factor $g_e\ge0$. Let $x_e=\sum_{(i,p):\,e\in p}x_{i,p}$ be the edge loads. Paths have travel times and emissions
--   $$\tau_{i,p}(x)=\sum_{e\in p}t_e(x_e),\qquad g_{i,p}=\sum_{e\in p}g_e .$$
--   Set
--   $$\beta=\tfrac45\cdot5^{-1/4}=4\cdot5^{-5/4}\approx0.535 .$$
--   Then:
--
--   1. $\tau$ is $(1,\beta)$-smooth on $F$ (Definition 3.1);
--   2. for every carbon price $\sigma\ge0$ (e.g. the social cost of carbon), every Wardrop equilibrium $x\in\mathrm{WE}(\sigma)$ satisfies
--   $$\langle\tau(x),x\rangle+\sigma G(x)\le\frac{1}{1-\beta}\Bigl(\langle\tau(y),y\rangle+\sigma G(y)\Bigr)\qquad\text{for all }y\in F,$$
--   with $\frac1{1-\beta}=\bigl(1-4\cdot5^{-5/4}\bigr)^{-1}\approx2.151$.
--
--   So in networks with the BPR travel times used in the computational study, a uniform carbon price at the social cost of carbon achieves the carbon-inclusive social optimum up to the classical price-of-anarchy factor for quartic latencies.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 6.1, p. 35, equation (15) (BPR travel times); Definition 3.1 and the PoA bound after it, p. 14; carbon pricing model, Section 1, p. 4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

namespace CarbonPricingTraffic

/-- **BPR networks: a carbon price at the social cost of carbon is within `1/(1 − 4·5^{−5/4}) ≈ 2.151`
of the carbon-inclusive optimum** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2: the BPR travel times (15) of Section 6.1, p. 35,
`τ_e(x_e) = α_e (1 + β_e (x_e/γ_e)^4)`, Definition 3.1 and the price-of-anarchy bound after it,
p. 14, and the carbon-pricing model of Section 1, p. 4). Let `E` be a finite set of edges,
`uses (i,p) e` say that path `p` of commodity `i` uses edge `e`, and let every edge carry a BPR
travel time `t_e(z) = A_e (1 + B_e (z/C_e)^4)` with `A_e, B_e ≥ 0`, `C_e > 0`, and an emission
factor `g_e ≥ 0`. With edge loads `x_e`, path travel times `τ_{i,p}(x) = ∑_{e ∈ p} t_e(x_e)` and
path emissions `g_{i,p} = ∑_{e ∈ p} g_e`, let `β = 4/5 · 5^{−1/4} = 4 · 5^{−5/4}`. Then `τ` is
`(1, β)`-smooth, and for every carbon price `σ ≥ 0` every Wardrop equilibrium `x ∈ WE(σ)` satisfies
`⟨τ(x), x⟩ + σ G(x) ≤ 1/(1 − β) · (⟨τ(y), y⟩ + σ G(y))` for every feasible `y`. -/
theorem section_6_1_bpr_carbon_poa (N : Inst) {E : Type} [Fintype E]
    (uses : N.Path → E → Prop) [∀ ip e, Decidable (uses ip e)] (A B C ge : E → ℝ)
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ e, 0 ≤ B e) (hC : ∀ e, 0 < C e) (hge : ∀ e, 0 ≤ ge e)
    (σ : ℝ) (hσ : 0 ≤ σ) :
    let load : N.Flow → E → ℝ := fun x e => ∑ ip ∈ Finset.univ.filter (fun ip => uses ip e), x ip
    let τ : N.Flow → N.Flow := fun x ip =>
      ∑ e ∈ Finset.univ.filter (uses ip), A e * (1 + B e * (load x e / C e) ^ 4)
    let g0 : N.Path → ℝ := fun ip => ∑ e ∈ Finset.univ.filter (uses ip), ge e
    let β : ℝ := 4 / 5 * (5 : ℝ) ^ (-(1 / 4 : ℝ))
    IsSmooth N τ 1 β ∧ ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ ip, τ x ip * x ip + σ * N.G1 g0 x ≤ 1 / (1 - β) * (∑ ip, τ y ip * y ip + σ * N.G1 g0 y) := by sorry

end CarbonPricingTraffic

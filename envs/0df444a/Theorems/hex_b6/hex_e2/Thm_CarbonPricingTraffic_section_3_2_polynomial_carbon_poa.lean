-- Prove2me | Theorems.hex_b6.hex_e2.Thm_CarbonPricingTraffic_section_3_2_polynomial_carbon_poa
-- name    : CarbonPricingTraffic.section_3_2_polynomial_carbon_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:08:20.88347+00:00
-- url     : https://prove2.me/theorems/b6e24db4-6279-5c8f-91ab-f22d52c9da71
-- title:
--   Polynomial networks: carbon pricing at the social cost of carbon is within $1/(1-\beta(d))$ of the optimum
-- statement:
--   Let $\delta_{e,(i,p)}\ge0$ be edge–path incidence weights, with edge loads $\ell_e(x)=\sum_{(i,p)}\delta_{e,(i,p)}x_{i,p}$. Let the travel times be polynomial in the edge loads with nonnegative coefficients and degrees in a finite set $K\subseteq[0,d]$:
--   $$\tau_{i,p}(x)=\sum_{\kappa\in K}\sum_{e}\delta_{e,(i,p)}\,a_{\kappa,e}\,\ell_e(x)^{\kappa},\qquad a_{\kappa,e}\ge0 .$$
--   Let the emission factors $g_{i,p}\ge0$ be constant, with total emission $G(x)=\sum_{i,p}g_{i,p}x_{i,p}$, and let the carbon price be $\sigma\ge0$ (e.g. the social cost of carbon). With
--   $$\beta(0)=0,\qquad\beta(d)=\frac{d}{(d+1)^{(d+1)/d}}\quad(d>0),$$
--   every Wardrop equilibrium $x\in\mathrm{WE}(\sigma)$ satisfies
--   $$\langle\tau(x),x\rangle+\sigma G(x)\le\frac{1}{1-\beta(d)}\Bigl(\langle\tau(y),y\rangle+\sigma G(y)\Bigr)\qquad\text{for every }y\in F.$$
--
--   For $d=1$ the factor is $4/3$, and for $d=4$ (the BPR functions of the computational study) it is about $2.151$. This is the classical price-of-anarchy factor recalled in Section 1.1, now for the carbon-inclusive social cost of a carbon-priced network.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 7 (classical PoA factor 1/(1-beta(d)) for polynomials of degree d); Definition 3.1, p. 14; proof of Corollary 4.3, p. 23; carbon pricing model, Section 1, p. 4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Polynomial networks: carbon pricing at the social cost of carbon is within `1/(1 − β(d))` of
the carbon-inclusive optimum** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic
Networks, arXiv:2508.09280v2, Section 1.1, p. 7: "the smoothness argument gives the classical
price-of-anarchy relaxation factor `1/(1 − β(d))` for polynomials of degree `d`, where `β(0) = 0` and
`β(d) = d/(d+1)^{(d+1)/d}`", Definition 3.1, p. 14, and the proof of Corollary 4.3, p. 23, applied to
the travel times in the carbon-pricing model of Section 1, p. 4). Let `δ_{e,(i,p)} ≥ 0` be edge–path
incidence weights with edge loads `ℓ_e(x) = ∑ δ_{e,(i,p)} x_{i,p}`, let `K ⊆ [0, d]` be a finite set
of degrees, `a_{κ,e} ≥ 0`, and let the travel times be polynomial in the edge loads,
`τ_{i,p}(x) = ∑_{κ ∈ K} ∑_e δ_{e,(i,p)} a_{κ,e} ℓ_e(x)^κ`. Let the emission factors `g_{i,p} ≥ 0` be
constant and the carbon price `σ ≥ 0`. Then every Wardrop equilibrium `x ∈ WE(σ)` satisfies
`⟨τ(x), x⟩ + σ G(x) ≤ 1/(1 − β(d)) · (⟨τ(y), y⟩ + σ G(y))` for every feasible `y`. -/
theorem section_3_2_polynomial_carbon_poa (N : Inst) {E : Type} [Fintype E]
    (δ : E → N.Path → ℝ) (hδ : ∀ e k, 0 ≤ δ e k) (K : Finset ℝ) (d : ℝ) (hd : 0 ≤ d)
    (hK : ∀ κ ∈ K, 0 ≤ κ ∧ κ ≤ d) (a : ℝ → E → ℝ) (ha : ∀ κ e, 0 ≤ a κ e)
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) (σ : ℝ) (hσ : 0 ≤ σ) :
    let τ : N.Flow → N.Flow := fun x k => ∑ κ ∈ K, ∑ e, δ e k * (a κ e * (∑ l, δ e l * x l) ^ κ)
    ∀ x ∈ N.WE1 τ g0 σ, ∀ y ∈ N.feasible,
      ∑ ip, τ x ip * x ip + σ * N.G1 g0 x ≤
        1 / (1 - betaFn d) * (∑ ip, τ y ip * y ip + σ * N.G1 g0 y) := by sorry

end CarbonPricingTraffic

-- Prove2me | Theorems.hex_c8.hex_aa.Thm_CarbonPricingTraffic_lemma_4_1_heterogeneous_bound
-- name    : CarbonPricingTraffic.lemma_4_1_heterogeneous_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:17:56.45786+00:00
-- url     : https://prove2.me/theorems/c8aa6443-3302-5fe6-b13b-7fbb1d4dd9d8
-- title:
--   Heterogeneous valuations: emissions grow at most by the valuation ratio
-- statement:
--   Heterogeneous populations, who trade off time against money differently, are modeled by commodity-specific factors: a unit of flow of commodity $i$ on path $p$ emits $e_{i,p}\ge0$, and its perceived cost under the carbon price $\lambda$ is $\tau_{i,p}(x)+\lambda\,\alpha_ie_{i,p}$, where $\alpha_i$ is the commodity's time–money trade-off. Write
--   $$G(x)=\sum_{i,p}\alpha_ie_{i,p}x_{i,p}\quad\text{(priced externality)},\qquad E(x)=\sum_{i,p}e_{i,p}x_{i,p}\quad\text{(physical emission)}.$$
--   Let the travel times $\tau$ be monotone on $F$, and let $0<a\le\alpha_i\le b$ for all commodities $i$. Let $\lambda_1<\lambda_2$ and let $x^1\in\mathrm{WE}(\lambda_1)$, $x^2\in\mathrm{WE}(\lambda_2)$. Then
--
--   1. $G(x^2)\le G(x^1)$;
--   2. $a\,E(x^2)\le b\,E(x^1)$, that is,
--   $$E(x^2)\;\le\;\frac{b}{a}\,E(x^1).$$
--
--   With heterogeneous valuations, raising the carbon price can increase physical emissions, but only by at most the ratio $b/a$ of the largest to the smallest time–money trade-off. For a homogeneous population ($a=b$) physical emissions are nonincreasing, as in Lemma 4.1.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 4 (heterogeneous populations in carbon pricing) and Lemma 4.1, p. 25; for monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Heterogeneous valuations: physical emissions grow at most by the valuation ratio**
(Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2,
p. 4: carbon pricing with heterogeneous populations, modeled by priced factors
`g_{i,p} = α_i e_{i,p}`; and Lemma 4.1, p. 25, here for monotone travel times). Let `τ` be monotone
on `F`, let `e ≥ 0` be the physical emission factors and let the time–money trade-offs satisfy
`0 < a ≤ α_i ≤ b`. For prices `λ₁ < λ₂` and equilibria `x₁ ∈ WE(λ₁)`, `x₂ ∈ WE(λ₂)` with respect to
the priced factors `α_i e_{i,p}`, the priced externality does not increase and the physical
emission `E(x) = ∑ e_{i,p} x_{i,p}` satisfies `a E(x₂) ≤ b E(x₁)`, i.e. `E(x₂) ≤ (b/a) E(x₁)`. -/
theorem lemma_4_1_heterogeneous_bound (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (e : N.Path → ℝ) (he : ∀ ip, 0 ≤ e ip) (α : N.I → ℝ) (a b : ℝ) (ha : 0 < a)
    (hα : ∀ i, a ≤ α i ∧ α i ≤ b) (l₁ l₂ : ℝ) (hl : l₁ < l₂) (x₁ x₂ : N.Flow)
    (hx₁ : x₁ ∈ N.WE1 τ (fun ip => α ip.1 * e ip) l₁)
    (hx₂ : x₂ ∈ N.WE1 τ (fun ip => α ip.1 * e ip) l₂) :
    N.G1 (fun ip => α ip.1 * e ip) x₂ ≤ N.G1 (fun ip => α ip.1 * e ip) x₁ ∧
      a * N.G1 e x₂ ≤ b * N.G1 e x₁ := by sorry

end CarbonPricingTraffic

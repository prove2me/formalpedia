-- Prove2me | Theorems.hex_af.hex_9a.Thm_CarbonPricingTraffic_section_7_revenue_recycling
-- name    : CarbonPricingTraffic.section_7_revenue_recycling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:16:47.432881+00:00
-- url     : https://prove2.me/theorems/af9a6674-8982-53fa-908e-4ac33a879a87
-- title:
--   Carbon pricing with lump-sum revenue recycling: net cost $t_i + \lambda(e_i - \bar e)$
-- statement:
--   Section 7 (p. 40) names the distributional effects of pricing as a natural next step. A standard way to make a carbon price politically viable is to return its revenue to the travellers as an equal per-capita lump sum. This theorem gives the exact accounting of who gains and who loses under such recycling at an equilibrium.
--
--   **Setting.** Let $g_{i,p}$ be a constant single externality, $\lambda$ a price and $x\in\mathrm{WE}(\lambda)$ a Wardrop equilibrium. For each commodity $i$ define the following quantities.
--
--   - Its equilibrium cost is $\pi_i=\min_{p}\bigl(\tau_{i,p}(x)+\lambda g_{i,p}\bigr)$.
--   - Its average travel time is $t_i=\frac1{d_i}\sum_p\tau_{i,p}(x)\,x_{i,p}$.
--   - Its average emission per traveller is $e_i=\frac1{d_i}\sum_p g_{i,p}\,x_{i,p}$.
--
--   Let $D=\sum_id_i$ be the total demand and $\bar e=G(x)/D$ the network-wide average emission per traveller. The carbon revenue $\lambda G(x)$ is returned as the per-capita rebate $\lambda\bar e$.
--
--   **Statement.**
--
--   1. $\pi_i=t_i+\lambda e_i$ for every commodity $i$.
--   2. The net cost of a traveller of commodity $i$ after the rebate is
--   $$\pi_i-\lambda\bar e\;=\;t_i+\lambda\,(e_i-\bar e).$$
--   3. Aggregate net cost equals total travel time:
--   $$\sum_i d_i\bigl(\pi_i-\lambda\bar e\bigr)=\sum_{(i,p)}\tau_{i,p}(x)\,x_{i,p}.$$
--
--   With recycling, the carbon price therefore redistributes $\lambda(e_i-\bar e)$ per traveller from above-average to below-average emitters, for example from combustion-engine to electric or public-transport users. Its aggregate welfare effect is exactly the change in total travel time. That change can be negative, as in the Braess-type examples where a carbon price lowers every traveller's travel time.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40 ("Dynamic traffic and distributional effects of pricing are natural next steps"); model of Section 2, p. 9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Carbon pricing with lump-sum revenue recycling** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "Dynamic traffic and
distributional effects of pricing are natural next steps"). Let `x ∈ WE(λ)` for a constant single
externality `g`, let `π_i = min_p (τ_{i,p}(x) + λ g_{i,p})` be the equilibrium cost of commodity `i`,
`t_i = (∑_p τ_{i,p}(x) x_{i,p}) / d_i` its average travel time, `e_i = (∑_p g_{i,p} x_{i,p}) / d_i` its
average emission per traveller, `D = ∑_i d_i` and `ē = G(x)/D` the network-wide average emission.
Suppose the carbon revenue `λ G(x)` is returned as an equal per-capita rebate `λ ē`. Then
1. `π_i = t_i + λ e_i` for every commodity;
2. the net cost of commodity `i` is `π_i − λ ē = t_i + λ (e_i − ē)`: below-average emitters receive a net
   transfer, above-average emitters pay;
3. aggregate net cost equals total travel time: `∑_i d_i (π_i − λ ē) = ∑_{(i,p)} τ_{i,p}(x) x_{i,p}`. -/
theorem section_7_revenue_recycling (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (lam : ℝ)
    (x : N.Flow) (hx : x ∈ N.WE1 τ g0 lam) :
    let π : N.I → ℝ := fun i =>
      Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩)
    let t : N.I → ℝ := fun i => (∑ p : N.P i, τ x ⟨i, p⟩ * x ⟨i, p⟩) / N.d i
    let e : N.I → ℝ := fun i => (∑ p : N.P i, g0 ⟨i, p⟩ * x ⟨i, p⟩) / N.d i
    let ebar : ℝ := N.G1 g0 x / ∑ i, N.d i
    (∀ i, π i = t i + lam * e i) ∧
    (∀ i, π i - lam * ebar = t i + lam * (e i - ebar)) ∧
    ∑ i, N.d i * (π i - lam * ebar) = ∑ ip, τ x ip * x ip := by sorry

end CarbonPricingTraffic

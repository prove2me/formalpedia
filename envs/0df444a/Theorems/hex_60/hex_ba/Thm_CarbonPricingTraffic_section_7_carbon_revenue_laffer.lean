-- Prove2me | Theorems.hex_60.hex_ba.Thm_CarbonPricingTraffic_section_7_carbon_revenue_laffer
-- name    : CarbonPricingTraffic.section_7_carbon_revenue_laffer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:54:39.078047+00:00
-- url     : https://prove2.me/theorems/60ba1bc7-82fa-5104-a912-7eee61da6614
-- title:
--   High-price threshold for bounded travel times and the carbon-revenue Laffer curve
-- statement:
--   This theorem describes what high carbon prices do in networks with bounded travel times, and the shape of the resulting revenue curve. It generalizes the price threshold that underlies Theorem 5.3 for piecewise-affine networks, and it relates to the toll-revenue questions discussed in Section 1.2.
--
--   Consider a network with commodities $i\in I$, demands $d_i>0$, travel times satisfying $0\le\tau_p(x)\le M$ for all feasible flows $x$ and all paths $p$, and constant emission factors $g_p\ge0$. Let
--   $$m_i=\min_{p\in P_i}g_{i,p},\qquad G_{\min}=\sum_{i\in I}d_i\,m_i ,$$
--   so $G_{\min}$ is the least total emission of any feasible flow. The carbon revenue at price $t$ and equilibrium $x\in WE(t)$ is $t\,G(x)$. Then:
--
--   1. **Threshold.** There is a price $t_0\ge0$ such that for every $t\ge t_0$, every equilibrium $x\in WE(t)$ uses only minimum-emission paths ($x_p>0$ implies $g_p=m_i$ for $p\in P_i$), and hence $G(x)=G_{\min}$.
--   2. **Laffer curve.** If $G_{\min}=0$, the revenue is bounded: there is $R$ with $t\,G(x)\le R$ for all $t\ge0$ and all $x\in WE(t)$. Above the threshold the revenue is exactly $0$.
--   3. **Unbounded revenue.** If $G_{\min}>0$, then for every $R$ there is a price $t\ge0$ at which every equilibrium yields revenue $t\,G(x)>R$.
--
--   Once travel times are bounded, emission differences dominate route choice at high prices. A carbon price therefore achieves the minimum feasible emission level at a finite price. Whether it remains a revenue source then depends only on whether every commodity has an emission-free route.
--
--
--   **Citation note.** The page reference in the Lean docstring is off; the correct reference is Theorem 5.3, p. 35 of arXiv:2508.09280v2.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Theorem 5.3, p. 35 (price threshold / unbounded price interval for piecewise-affine networks), generalized to bounded travel times; Section 1.2, p. 8 (toll revenue); Section 6, p. 36 (minimum feasible emission)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **High-price threshold and the carbon revenue curve** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2: generalizes the price threshold behind
Theorem 5.3, pp. 33–35, from piecewise-affine networks to arbitrary bounded travel times; revenue
`λ G(x)` as in the toll-revenue literature of Section 1.2, p. 8). Let the travel times satisfy
`0 ≤ τ ≤ M` on the feasible flows and let the emission factors `g ≥ 0` be constant. Write
`m_i = min_{p ∈ P_i} g_{i,p}` and `G_min = ∑_i d_i m_i` (the minimum feasible emission). Then
1. there is a threshold `t₀ ≥ 0` such that for every `t ≥ t₀` every `x ∈ WE(t)` uses only
   minimum-emission paths and has `G(x) = G_min`;
2. if `G_min = 0`, the carbon revenue `t G(x)` is bounded over all prices `t ≥ 0` and all
   `x ∈ WE(t)` (and vanishes above the threshold): a Laffer curve;
3. if `G_min > 0`, the revenue is unbounded: for every `R` there is a price at which every
   equilibrium yields revenue above `R`. -/
theorem section_7_carbon_revenue_laffer (N : Inst) (τ : N.Flow → N.Flow) (M : ℝ)
    (hM : ∀ x ∈ N.feasible, ∀ ip, 0 ≤ τ x ip ∧ τ x ip ≤ M) (g0 : N.Path → ℝ)
    (hg0 : ∀ ip, 0 ≤ g0 ip) :
    let m : N.I → ℝ := fun i => Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => g0 ⟨i, p⟩)
    let Gmin : ℝ := ∑ i, N.d i * m i
    (∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x ∈ N.WE1 τ g0 t,
      (∀ ip, 0 < x ip → g0 ip = m ip.1) ∧ N.G1 g0 x = Gmin) ∧
    (Gmin = 0 → ∃ R : ℝ, ∀ t, 0 ≤ t → ∀ x ∈ N.WE1 τ g0 t, t * N.G1 g0 x ≤ R) ∧
    (0 < Gmin → ∀ R : ℝ, ∃ t, 0 ≤ t ∧ ∀ x ∈ N.WE1 τ g0 t, R < t * N.G1 g0 x) := by sorry

end CarbonPricingTraffic

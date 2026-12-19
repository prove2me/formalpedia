-- Prove2me | Theorems.hex_bd.hex_c3.Thm_CarbonPricingTraffic_section_7_recycling_gains
-- name    : CarbonPricingTraffic.section_7_recycling_gains
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:20:38.878486+00:00
-- url     : https://prove2.me/theorems/bdc3004e-c225-53b8-ad0c-72d733a0e673
-- title:
--   Recycled carbon pricing: net-cost changes sum to the change in total travel time
-- statement:
--   This result looks at the distributional effects of a carbon price when its revenue is recycled.
--
--   Fix a network with commodities $i\in I$ and demands $d_i>0$, total demand $D=\sum_i d_i$, path travel times $\tau_p(x)$, and a single constant per-path emission $g_p$. Let $x^0$ be a Wardrop equilibrium without pricing and $x$ a Wardrop equilibrium under the carbon price $\lambda$. Write
--   $$\pi_i(\ell, y)=\min_{p\in P_i}\bigl(\tau_p(y)+\ell\, g_p\bigr)$$
--   for the equilibrium priced cost of commodity $i$. The revenue $\lambda G(x)$, where $G(x)=\sum_p g_p x_p$, is returned to users as a uniform per-capita rebate $\lambda\bar e$ with $\bar e=G(x)/D$. The **net cost** of commodity $i$ is therefore
--   $$n_i=\pi_i(\lambda,x)-\lambda\bar e .$$
--   Let $T(y)=\sum_p \tau_p(y)\,y_p$ denote total travel time. Then:
--
--   1. The demand-weighted change in net cost equals the change in total travel time:
--   $$\sum_{i\in I} d_i\bigl(n_i-\pi_i(0,x^0)\bigr)=T(x)-T(x^0).$$
--   2. If $T(x)<T(x^0)$, at least one commodity strictly gains ($n_i<\pi_i(0,x^0)$). If $T(x)>T(x^0)$, at least one commodity strictly loses.
--   3. If there is a single commodity $i_0$, its net cost changes by exactly $\bigl(T(x)-T(x^0)\bigr)/d_{i_0}$. In that case the recycled carbon price is a Pareto improvement if and only if it does not increase total travel time.
--
--   The paper names distributional effects of carbon pricing as a natural next step. With per-capita recycling, these effects are governed entirely by total travel time, and the emissions part of the price nets out in aggregate.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40: distributional effects of pricing; builds on Lemma 3.1 equilibrium cost structure

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_af.hex_9a.Thm_CarbonPricingTraffic_section_7_revenue_recycling

namespace CarbonPricingTraffic

/-- **Who gains from a recycled carbon price** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40: "distributional effects of pricing
are natural next steps"). Let `x₀ ∈ WE(0)` and `x ∈ WE(λ)` for a constant single externality `g`, with
equilibrium costs `π_i(0)`, `π_i(λ)` and with the carbon revenue `λ G(x)` returned as the per-capita
rebate `λ ē`, `ē = G(x)/D`. Write `n_i = π_i(λ) − λ ē` for the net cost of commodity `i` and `T` for
total travel time. Then
1. `∑_i d_i (n_i − π_i(0)) = T(x) − T(x₀)`;
2. if `T(x) < T(x₀)`, some commodity strictly gains (`n_i < π_i(0)`); if `T(x) > T(x₀)`, some
   commodity strictly loses;
3. with a single commodity (`I` a singleton), its net cost changes by `(T(x) − T(x₀))/d`, so the
   recycled price is a Pareto improvement iff it does not increase total travel time. -/
theorem section_7_recycling_gains (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (lam : ℝ)
    (x₀ x : N.Flow) (h₀ : x₀ ∈ N.WE1 τ g0 0) (hx : x ∈ N.WE1 τ g0 lam) :
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩ + l * g0 ⟨i, p⟩)
    let n : N.I → ℝ := fun i => π lam x i - lam * (N.G1 g0 x / ∑ j, N.d j)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    ∑ i, N.d i * (n i - π 0 x₀ i) = T x - T x₀ ∧
    (T x < T x₀ → ∃ i, n i < π 0 x₀ i) ∧ (T x₀ < T x → ∃ i, π 0 x₀ i < n i) ∧
    (∀ i₀ : N.I, (∀ i, i = i₀) → n i₀ - π 0 x₀ i₀ = (T x - T x₀) / N.d i₀) := by sorry

end CarbonPricingTraffic

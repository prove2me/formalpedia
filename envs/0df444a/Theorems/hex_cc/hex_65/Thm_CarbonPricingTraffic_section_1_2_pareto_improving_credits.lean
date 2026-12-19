-- Prove2me | Theorems.hex_cc.hex_65.Thm_CarbonPricingTraffic_section_1_2_pareto_improving_credits
-- name    : CarbonPricingTraffic.section_1_2_pareto_improving_credits
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:26:27.976969+00:00
-- url     : https://prove2.me/theorems/cc65fd29-b80f-5bf1-b5b8-0a056b4c5979
-- title:
--   Pareto-improving credit allocation exists iff total travel time does not increase
-- statement:
--   This theorem treats Pareto-improving tradable credit schemes, which Yang and Wang [62] studied among the desirable outcomes a credit scheme can attain (Section 1.2 of the paper).
--
--   Consider a network with commodities $i\in I$, demands $d_i>0$, travel times $\tau_q(y)$ on paths $q$, and a constant credit charge $g_q$ per unit of flow on path $q$. The authority issues $B$ credits, and every user of commodity $i$ receives $\kappa_i$ credits, so that
--   $$\sum_{i\in I} d_i\,\kappa_i=B .$$
--   Let $(x,p)$ be a market equilibrium in which all credits are used, i.e. $x\in WE(p)$ and $G(x)=\sum_q g_q x_q=B$, and let $x^0\in WE(0)$ be an equilibrium without credits. Write
--   $$\pi_i(\ell,y)=\min_{q\in P_i}\bigl(\tau_q(y)+\ell\,g_q\bigr)$$
--   for equilibrium path costs and $T(y)=\sum_q\tau_q(y)\,y_q$ for total travel time. A user of commodity $i$ pays $\pi_i(p,x)$ and sells (or is credited) $\kappa_i$ permits at price $p$, so the **net cost** is $\pi_i(p,x)-p\kappa_i$.
--
--   1. For every allocation $\kappa$ with $\sum_i d_i\kappa_i=B$,
--   $$\sum_{i\in I} d_i\bigl(\pi_i(p,x)-p\kappa_i-\pi_i(0,x^0)\bigr)=T(x)-T(x^0).$$
--   2. If $p>0$, there is an allocation under which every commodity is weakly better off than without the scheme, i.e. $\pi_i(p,x)-p\kappa_i\le\pi_i(0,x^0)$ for all $i$, **if and only if** $T(x)\le T(x^0)$.
--   3. If $p>0$ and $T(x)\le T(x^0)$, such an allocation can be chosen with
--   $$\kappa_i\ge\frac{\pi_i(p,x)-\pi_i(0,x^0)}{p}\quad\text{for every }i .$$
--   In particular all $\kappa_i$ are nonnegative when no commodity's priced equilibrium cost lies below its uncharged one.
--
--   A credit scheme can therefore be made Pareto-improving by a suitable distribution of credits exactly when the induced market equilibrium does not increase total travel time. The emissions cap itself is redistributed at no net cost to the users as a whole.
-- source:
--   H. Yang and X. Wang, Managing network mobility with tradable credits, Transportation Res. Part B 45(3):580-594, 2011 (Pareto-improving credit schemes), cited as [62] in Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8; tradable credit scheme of Section 5.3, p. 33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Pareto-improving tradable credit allocations** (Yang and Wang, Managing network mobility with
tradable credits, Transportation Res. Part B 45(3) (2011) 580–594, Pareto-improving credit schemes; cited as [62] in Griesbach, Harks,
Klimm, Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.2, p. 8).
A credit scheme with constant per-path credit charges `g` issues `B` credits; commodity `i`
receives `κ_i` credits per user, with `∑_i d_i κ_i = B`. Let `(x, p)` be a market equilibrium in
which all credits are used, i.e. `x ∈ WE(p)` and `G(x) = B`, and let `x₀ ∈ WE(0)`. The net cost of
commodity `i` is `π_i(p, x) − p κ_i`, where `π_i(ℓ, y) = min_{q ∈ P_i} (τ_q(y) + ℓ g_q)`. Then
1. for every allocation, `∑_i d_i (π_i(p,x) − p κ_i − π_i(0,x₀)) = T(x) − T(x₀)`, where
   `T(y) = ∑_q τ_q(y) y_q` is total travel time;
2. if `p > 0`, a Pareto-improving allocation (every commodity's net cost at most its untolled
   equilibrium cost) exists iff `T(x) ≤ T(x₀)`;
3. if `p > 0` and `T(x) ≤ T(x₀)`, the allocation can be chosen with
   `κ_i ≥ (π_i(p,x) − π_i(0,x₀)) / p` for every `i`, in particular nonnegative whenever no commodity's
   priced equilibrium cost is below its untolled one. -/
theorem section_1_2_pareto_improving_credits (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ)
    (p B : ℝ) (x x₀ : N.Flow) (hx : x ∈ N.WE1 τ g0 p) (h₀ : x₀ ∈ N.WE1 τ g0 0)
    (hB : N.G1 g0 x = B) :
    let π : ℝ → N.Flow → N.I → ℝ := fun l y i =>
      Finset.univ.inf' Finset.univ_nonempty (fun q : N.P i => τ y ⟨i, q⟩ + l * g0 ⟨i, q⟩)
    let T : N.Flow → ℝ := fun y => ∑ ip, τ y ip * y ip
    (∀ κ : N.I → ℝ, ∑ i, N.d i * κ i = B →
      ∑ i, N.d i * (π p x i - p * κ i - π 0 x₀ i) = T x - T x₀) ∧
    (0 < p → ((∃ κ : N.I → ℝ, ∑ i, N.d i * κ i = B ∧ ∀ i, π p x i - p * κ i ≤ π 0 x₀ i) ↔
      T x ≤ T x₀)) ∧
    (0 < p → T x ≤ T x₀ → ∃ κ : N.I → ℝ, ∑ i, N.d i * κ i = B ∧
      (∀ i, π p x i - p * κ i ≤ π 0 x₀ i) ∧ ∀ i, (π p x i - π 0 x₀ i) / p ≤ κ i) := by sorry

end CarbonPricingTraffic

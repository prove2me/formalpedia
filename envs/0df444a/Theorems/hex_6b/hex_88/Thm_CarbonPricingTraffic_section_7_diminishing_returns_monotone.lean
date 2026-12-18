-- Prove2me | Theorems.hex_6b.hex_88.Thm_CarbonPricingTraffic_section_7_diminishing_returns_monotone
-- name    : CarbonPricingTraffic.section_7_diminishing_returns_monotone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T09:23:03.486296+00:00
-- url     : https://prove2.me/theorems/6b883ae3-1929-50bc-82ea-09374ba2d1d4
-- title:
--   Diminishing returns of the carbon price for monotone travel times
-- statement:
--   Let the travel times $\tau$ be monotone on the set $F$ of feasible flows,
--   $$\langle\tau(x)-\tau(y),x-y\rangle\ge0\qquad\text{for all }x,y\in F,$$
--   and consider a single externality class with constant factors $g^0_{i,p}$, so $G(x)=\sum_{i,p}g^0_{i,p}x_{i,p}$. Let $t>0$ be a price and $x\in\mathrm{WE}(t)$ a Wardrop equilibrium. For a feasible flow $y\in F$ and a commodity $i$ with demand $d_i$, write
--   $$\overline\tau_i(y)=\max_{p\in P_i}\tau_{i,p}(y),\qquad \underline\tau_i(y)=\min_{p\in P_i}\tau_{i,p}(y)$$
--   for the largest and smallest path travel times of $i$ under $y$. Then for every $y\in F$:
--
--   1. $\displaystyle t\,\bigl(G(x)-G(y)\bigr)\le\langle\tau(y),y-x\rangle$;
--   2. $\displaystyle \langle\tau(y),y-x\rangle\le\sum_{i\in I}d_i\bigl(\overline\tau_i(y)-\underline\tau_i(y)\bigr)$;
--   3. consequently
--   $$G(x)-G(y)\;\le\;\frac{1}{t}\sum_{i\in I}d_i\bigl(\overline\tau_i(y)-\underline\tau_i(y)\bigr).$$
--
--   Taking for $y$ a flow of minimal externality shows that the remaining emission-reduction potential at price $t$ is at most $C/t$, where the constant $C$ depends only on the travel-time spread at $y$. This is a worst-case form of the diminishing returns observed in the computational study (Sections 6.2 and 7): most of the attainable reduction is achieved at moderate prices. It requires only monotone travel times, without a potential.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 39, and Section 6.2, p. 36 (emission reduction concentrated at low prices); worst-case bound for monotone travel times

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Diminishing returns of the carbon price for monotone travel times** (Griesbach, Harks, Klimm,
Markl and Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 39: "a
substantial share of the attainable emission reduction occurs already at comparatively low prices,
whereas further price increases yield progressively smaller reductions"; and Section 6.2, p. 36).
Let `τ` be monotone on `F`, let a single externality class have constant factors `g0`, let `t > 0`
and `x ∈ WE(t)`. Then for every feasible flow `y`:
(1) `t (G(x) − G(y)) ≤ ⟨τ(y), y − x⟩`;
(2) `⟨τ(y), y − x⟩ ≤ ∑_i d_i (max_p τ_{i,p}(y) − min_p τ_{i,p}(y))`;
(3) hence `G(x) − G(y) ≤ (∑_i d_i (max_p τ_{i,p}(y) − min_p τ_{i,p}(y))) / t`: the remaining
reduction potential decays like `1/t`. -/
theorem section_7_diminishing_returns_monotone (N : Inst) (τ : N.Flow → N.Flow)
    (hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (t : ℝ) (ht : 0 < t) (x : N.Flow) (hx : x ∈ N.WE1 τ g0 t)
    (y : N.Flow) (hy : y ∈ N.feasible) :
    t * (N.G1 g0 x - N.G1 g0 y) ≤ ∑ ip, τ y ip * (y ip - x ip) ∧
      ∑ ip, τ y ip * (y ip - x ip) ≤
        ∑ i, N.d i * (Finset.univ.sup' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩) -
          Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩)) ∧
      N.G1 g0 x - N.G1 g0 y ≤
        (∑ i, N.d i * (Finset.univ.sup' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩) -
          Finset.univ.inf' Finset.univ_nonempty (fun p : N.P i => τ y ⟨i, p⟩))) / t := by sorry

end CarbonPricingTraffic

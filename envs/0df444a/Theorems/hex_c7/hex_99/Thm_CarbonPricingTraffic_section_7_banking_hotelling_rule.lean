-- Prove2me | Theorems.hex_c7.hex_99.Thm_CarbonPricingTraffic_section_7_banking_hotelling_rule
-- name    : CarbonPricingTraffic.section_7_banking_hotelling_rule
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:45:06.845303+00:00
-- url     : https://prove2.me/theorems/c7994e04-cf22-5b3d-8cc9-66998592fc2d
-- title:
--   Hotelling rule for banked traffic credits: prices $t/w_s$ minimize discounted total potential
-- statement:
--   This theorem is the discounted version of intertemporal credit banking: the classical Hotelling rule, by which the price of a banked permit grows at the rate of interest. It addresses the dynamic-traffic outlook of Section 7 and the dynamic credit schemes cited in Section 1.2.
--
--   Let $S$ be a finite set of periods. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ with a convex potential $\Phi_s$ (Definition 4.1), and constant emission factors $g_s$, with $G_s(y)=\sum_qg_{s,q}y_q$. Costs of period $s$ are weighted by a discount factor $w_s>0$, for example $w_s=(1+r)^{-s}$ for an interest rate $r$. Let $t\ge0$ be a present-value credit price, and let period $s$ face the **current-value price** $t/w_s$. Suppose $x_s\in WE_s(t/w_s)$ for every $s$, and
--   $$\sum_sG_s(x_s)\le B,\qquad t\Bigl(B-\sum_sG_s(x_s)\Bigr)=0 .$$
--   Then:
--
--   1. $(x_s)_{s\in S}$ minimizes the discounted total potential:
--   $$\sum_s w_s\,\Phi_s(x_s)\ \le\ \sum_sw_s\,\Phi_s(y_s)\quad\text{for every feasible family with }\sum_sG_s(y_s)\le B .$$
--   2. Discounted prices are equal across periods: $w_s\cdot(t/w_s)=t$ for all $s$.
--
--   With $w_s=(1+r)^{-s}$, the current-value price $t(1+r)^s$ rises at the interest rate (Hotelling's rule). A credit market that allows banking implements the aggregate cap at the least discounted total cost.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (dynamic credit schemes [41], [4]); Proposition 4.1, p. 18; Section 5.3, p. 33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

namespace CarbonPricingTraffic

/-- **Hotelling rule for banked credits under discounting** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, dynamic traffic;
Section 1.2, p. 8, dynamic credit schemes [41, 4]; market equilibria of Section 5.3, p. 33).
Periods `s ∈ S` are static instances `N_s` whose travel times have convex potentials `Φ_s`, with
constant emission factors `g_s`, and period `s` costs are weighted by a discount factor `w_s > 0`.
Let `t ≥ 0` and let period `s` face the price `t / w_s` (the present-value price `t` grown at the
interest rate), with equilibria `x_s ∈ WE_s(t / w_s)`, `∑_s G_s(x_s) ≤ B` and
`t (B − ∑_s G_s(x_s)) = 0`. Then
1. `(x_s)` minimizes the discounted total potential `∑_s w_s Φ_s(y_s)` over all feasible families with
   `∑_s G_s(y_s) ≤ B`;
2. the discounted prices coincide: `w_s · (t / w_s) = t` for every period `s`. -/
theorem section_7_banking_hotelling_rule {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (Φ : ∀ s, (N s).Flow → ℝ)
    (hΦ : ∀ s, IsConvexPotential (N s).feasible (Φ s) (τ s)) (g0 : ∀ s, (N s).Path → ℝ)
    (w : S → ℝ) (hw : ∀ s, 0 < w s) (B t : ℝ) (ht : 0 ≤ t) (x : ∀ s, (N s).Flow)
    (hx : ∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) (t / w s))
    (hB : ∑ s, (N s).G1 (g0 s) (x s) ≤ B) (hcs : t * (B - ∑ s, (N s).G1 (g0 s) (x s)) = 0) :
    (∀ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) → ∑ s, (N s).G1 (g0 s) (y s) ≤ B →
      ∑ s, w s * Φ s (x s) ≤ ∑ s, w s * Φ s (y s)) ∧
    ∀ s, w s * (t / w s) = t := by sorry

end CarbonPricingTraffic

-- Prove2me | Theorems.hex_78.hex_9f.Thm_CarbonPricingTraffic_section_7_intertemporal_banking_exists
-- name    : CarbonPricingTraffic.section_7_intertemporal_banking_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:42:49.20704+00:00
-- url     : https://prove2.me/theorems/789fffee-f671-5865-8980-53ab8d788b0d
-- title:
--   Existence of an intertemporal banking equilibrium with a uniform credit price
-- statement:
--   This theorem establishes existence for the intertemporal credit market with banking. It is the existence counterpart of the efficiency results for banking, and it addresses the dynamic-traffic outlook of Section 7 and the dynamic credit schemes cited in Section 1.2.
--
--   Let $S$ be a finite set of periods. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ continuous on $F_s$, and constant nonnegative credit charges $g_{s,q}\ge0$, with $G_s(y)=\sum_q g_{s,q}y_q$. Suppose the aggregate cap $B$ is feasible: some family $(y_s)_{s\in S}$ with $y_s\in F_s$ satisfies $\sum_sG_s(y_s)\le B$. Then there exist a single price $t\ge0$ and flows $x_s\in WE_s(t)$, one Wardrop equilibrium for each period at that common price, such that
--   $$\sum_{s\in S}G_s(x_s)\le B\qquad\text{and}\qquad t\Bigl(\sum_{s\in S}G_s(x_s)-B\Bigr)=0 .$$
--
--   In words, when credits can be banked across periods, a market-clearing uniform credit price always exists. No potential is needed, only continuity of the travel times. Combined with the efficiency results, such an equilibrium achieves the aggregate cap at least total cost whenever the travel times have convex potentials.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (dynamic credit schemes [41], [4]); Section 5.3, pp. 33-34 (existence of market equilibria)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Existence of an intertemporal banking equilibrium** (Griesbach, Harks, Klimm, Markl and Warode,
Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, dynamic traffic;
Section 1.2, p. 8, dynamic credit schemes [41, 4]; existence of market equilibria, Section 5.3,
pp. 33–34). Consider finitely many periods `s ∈ S` with static instances `N_s`, travel times `τ_s`
continuous on the feasible flows and constant nonnegative credit charges `g_s`, and let the aggregate
cap `B` be feasible (some feasible family `(y_s)` has `∑_s G_s(y_s) ≤ B`). Then there are a single
price `t ≥ 0` and equilibria `x_s ∈ WE_s(t)` in every period with `∑_s G_s(x_s) ≤ B` and
`t (∑_s G_s(x_s) − B) = 0`. -/
theorem section_7_intertemporal_banking_exists {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (hτ : ∀ s, ContinuousOn (τ s) (N s).feasible)
    (g0 : ∀ s, (N s).Path → ℝ) (hg0 : ∀ s ip, 0 ≤ g0 s ip) (B : ℝ)
    (hB : ∃ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) ∧ ∑ s, (N s).G1 (g0 s) (y s) ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x : ∀ s, (N s).Flow, (∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) t) ∧
      ∑ s, (N s).G1 (g0 s) (x s) ≤ B ∧ t * (∑ s, (N s).G1 (g0 s) (x s) - B) = 0 := by sorry

end CarbonPricingTraffic

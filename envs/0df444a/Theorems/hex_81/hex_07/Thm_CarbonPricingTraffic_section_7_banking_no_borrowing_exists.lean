-- Prove2me | Theorems.hex_81.hex_07.Thm_CarbonPricingTraffic_section_7_banking_no_borrowing_exists
-- name    : CarbonPricingTraffic.section_7_banking_no_borrowing_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:51:35.436315+00:00
-- url     : https://prove2.me/theorems/8107ff52-7cec-5f79-a87a-8a470eb0d3a4
-- title:
--   Existence of equilibria for credit banking without borrowing
-- statement:
--   This theorem establishes existence for a credit market in which credits can be banked but not borrowed. It complements the efficiency result for such markets, and it addresses the dynamic-traffic outlook of Section 7 and the dynamic credit schemes cited in Section 1.2.
--
--   Let the periods be $s=0,1,\dots,n-1$. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ continuous on $F_s$, and constant emission factors $g_s$, with $G_s(y)=\sum_qg_{s,q}y_q$. Cumulative emissions up to period $r$ are capped by the cumulative allocation $A_r$. Assume Slater's condition: some feasible family $(y_s)$ satisfies every cumulative cap strictly,
--   $$\sum_{s\le r}G_s(y_s)<A_r\qquad(r=0,\dots,n-1).$$
--   Then there exist multipliers $\mu_r\ge0$ and flows $x_s\in WE_s(p_s)$, one Wardrop equilibrium per period at the price
--   $$p_s=\sum_{r\ge s}\mu_r ,$$
--   such that every cumulative cap holds, $\sum_{s\le r}G_s(x_s)\le A_r$, and complementary slackness holds:
--   $$\mu_r\Bigl(\sum_{s\le r}G_s(x_s)-A_r\Bigr)=0\qquad\text{for all }r .$$
--
--   In words, a no-borrowing credit market with continuous travel times always has an equilibrium. By the companion efficiency theorem, its prices fall over time, and when the travel times have convex potentials it attains the least total potential under the cumulative caps.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (dynamic credit schemes [41], [4]); Section 5.3, p. 33 (multi-class market equilibria)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Existence of equilibria for banking without borrowing** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, dynamic traffic;
Section 1.2, p. 8, dynamic credit schemes [41, 4]; multi-class market equilibria of Section 5.3,
p. 33). Periods `s = 0, …, n − 1` are static instances `N_s` with travel times `τ_s` continuous on
the feasible flows and constant emission factors `g_s`; cumulative emissions up to period `r` are
capped by `A_r`. If some feasible family satisfies every cumulative cap strictly, then there are
multipliers `μ_r ≥ 0` and equilibria `x_s ∈ WE_s(p_s)` at the prices `p_s = ∑_{r ≥ s} μ_r` such
that every cumulative cap holds and `μ_r (∑_{s ≤ r} G_s(x_s) − A_r) = 0` for every `r`. -/
theorem section_7_banking_no_borrowing_exists {n : ℕ} (N : Fin n → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (hτ : ∀ s, ContinuousOn (τ s) (N s).feasible)
    (g0 : ∀ s, (N s).Path → ℝ) (A : Fin n → ℝ)
    (hA : ∃ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) ∧
      ∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (y s) < A r) :
    ∃ μ : Fin n → ℝ, (∀ r, 0 ≤ μ r) ∧ ∃ x : ∀ s, (N s).Flow,
      (∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) (∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r)) ∧
      (∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s) ≤ A r) ∧
      ∀ r, μ r * (∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s) - A r) = 0 := by sorry

end CarbonPricingTraffic

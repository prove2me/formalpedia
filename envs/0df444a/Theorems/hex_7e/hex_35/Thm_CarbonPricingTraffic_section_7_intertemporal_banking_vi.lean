-- Prove2me | Theorems.hex_7e.hex_35.Thm_CarbonPricingTraffic_section_7_intertemporal_banking_vi
-- name    : CarbonPricingTraffic.section_7_intertemporal_banking_vi
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:41:04.999737+00:00
-- url     : https://prove2.me/theorems/7e350665-59de-573d-81ed-c48ae18e132e
-- title:
--   Intertemporal banking with monotone travel times: the uniform-price equilibrium solves the aggregate-cap VI
-- statement:
--   This theorem extends the efficiency of intertemporal credit banking to travel times without a potential. Instead of minimizing a potential, the uniform-price equilibrium solves the variational inequality of the aggregate-cap problem, in the spirit of Smith's variational characterization of equilibria [54] (Section 1.2). It addresses the dynamic-traffic outlook of Section 7.
--
--   Let $S$ be a finite set of periods. In period $s$ the traffic is a static instance $N_s$ with feasible flows $F_s$, travel times $\tau_s$ and constant emission factors $g_s$, with total emission $G_s(y)=\sum_q g_{s,q}y_q$. A single credit price $t\ge0$ applies in every period. Let $x_s\in WE_s(t)$ be equilibria such that
--   $$\sum_{s\in S}G_s(x_s)\le B,\qquad t\Bigl(B-\sum_sG_s(x_s)\Bigr)=0 .$$
--   Then for every family $(y_s)_{s\in S}$ with $y_s\in F_s$ and $\sum_sG_s(y_s)\le B$:
--
--   1. (Stampacchia form)
--   $$\sum_{s\in S}\bigl\langle\tau_s(x_s),\,y_s-x_s\bigr\rangle\ \ge\ 0 ;$$
--   2. (Minty form) if every $\tau_s$ is monotone on $F_s$, i.e. $\langle\tau_s(u)-\tau_s(v),u-v\rangle\ge0$ for all $u,v\in F_s$, then also
--   $$\sum_{s\in S}\bigl\langle\tau_s(y_s),\,y_s-x_s\bigr\rangle\ \ge\ 0 .$$
--
--   Here $\langle a,b\rangle=\sum_q a_qb_q$. The theorem says that the uniform-price, aggregate-cap credit market selects exactly the equilibria of the intertemporal problem in which all periods share a single emission budget. When the travel times have convex potentials, this reduces to the potential-minimization form of banking.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 7 (Conclusion), p. 40 (dynamic traffic); Section 1.2, p. 8 (Smith's variational inequality [54]; dynamic credit schemes [41], [4]); Section 5.3, p. 33

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Intertemporal credit banking for monotone travel times: the uniform-price equilibrium solves the
aggregate-cap variational inequality** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in
Traffic Networks, arXiv:2508.09280v2, Section 7, p. 40, dynamic traffic; Section 1.2, p. 8, Smith's
variational inequality [54] and dynamic credit schemes [41, 4]; market equilibria of Section 5.3,
p. 33). Consider finitely many periods `s ∈ S` with static instances `N_s`, travel times `τ_s` and
constant emission factors `g_s`. Let one credit price `t ≥ 0` apply in every period, with equilibria
`x_s ∈ WE_s(t)`, `∑_s G_s(x_s) ≤ B` and `t (B − ∑_s G_s(x_s)) = 0`. Then for every family of
feasible flows `(y_s)` with `∑_s G_s(y_s) ≤ B`:
1. `∑_s ⟨τ_s(x_s), y_s − x_s⟩ ≥ 0` (Stampacchia form of the aggregate-cap variational inequality);
2. if every `τ_s` is monotone on the feasible flows, also `∑_s ⟨τ_s(y_s), y_s − x_s⟩ ≥ 0` (Minty form).
-/
theorem section_7_intertemporal_banking_vi {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (g0 : ∀ s, (N s).Path → ℝ) (B t : ℝ) (ht : 0 ≤ t)
    (x : ∀ s, (N s).Flow) (hx : ∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) t)
    (hB : ∑ s, (N s).G1 (g0 s) (x s) ≤ B) (hcs : t * (B - ∑ s, (N s).G1 (g0 s) (x s)) = 0)
    (y : ∀ s, (N s).Flow) (hy : ∀ s, y s ∈ (N s).feasible) (hyB : ∑ s, (N s).G1 (g0 s) (y s) ≤ B) :
    0 ≤ ∑ s, ∑ ip, τ s (x s) ip * (y s ip - x s ip) ∧
    ((∀ s, ∀ u ∈ (N s).feasible, ∀ v ∈ (N s).feasible,
        0 ≤ ∑ ip, (τ s u ip - τ s v ip) * (u ip - v ip)) →
      0 ≤ ∑ s, ∑ ip, τ s (y s) ip * (y s ip - x s ip)) := by sorry

end CarbonPricingTraffic

-- Prove2me | Theorems.hex_d3.hex_5f.Thm_CarbonPricingTraffic_theorem_3_3_extremal_not_necessary
-- name    : CarbonPricingTraffic.theorem_3_3_extremal_not_necessary
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:06:04.471605+00:00
-- url     : https://prove2.me/theorems/d35f0fc5-aa7c-5eaf-a74b-d2e532e256f7
-- title:
--   Extremality is not necessary for strict implementability
-- statement:
--   Theorem 3.3 shows that every extremal budget vector is strictly implementable for continuous travel times and constant externalities. Here $B$ is extremal if it is feasible and not a nontrivial convex combination of two distinct feasible budget vectors. Corollary 3.1 shows that for a single externality class every feasible budget is strictly implementable.
--
--   This statement shows that extremality is sufficient but not necessary. Consider one commodity of demand $1$ with a single path, travel time $\tau\equiv0$, one externality class with constant factor $g\equiv1$, and budget $B=2$. Then:
--
--   1. $B$ is strictly implementable: at price $\lambda=0$ the unique feasible flow is a Wardrop equilibrium, and every equilibrium has $G(x)=1\le2$;
--   2. $B$ is not extremal: the budgets $1$ and $3$ are feasible and distinct, and
--   $$
--   2=\tfrac12\cdot1+\tfrac12\cdot3 .
--   $$
--
--   The guarantee of Corollary 3.1 therefore extends beyond the extremal budgets covered by Theorem 3.3.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1 p. 6 and Theorem 3.3 / Corollary 3.1, pp. 12-13

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Extremality is not necessary for strict implementability** (Griesbach, Harks, Klimm, Markl and
Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 1.1, p. 6, and Theorem 3.3 /
Corollary 3.1, pp. 12-13: strict implementability holds "when the budget vector is extremal or there
is only one externality"). There is an instance with constant externalities (one commodity with a
single path, `τ = 0`, externality factor `1`) and a budget `B = 2` that is strictly implementable but
not extremal, since `2 = ½·1 + ½·3` with both `1` and `3` feasible. -/
theorem theorem_3_3_extremal_not_necessary :
    ∃ (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (B : Unit → ℝ),
      (∀ ip, 0 ≤ g0 ip) ∧ N.StrictlyImplementable τ (N.single g0) B ∧
        ¬ N.Extremal (N.single g0) B := by sorry

end CarbonPricingTraffic

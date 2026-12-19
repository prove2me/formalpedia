-- Prove2me | Theorems.hex_84.hex_7c.Thm_TimePriorityAuction_proposition_3_1
-- name    : TimePriorityAuction.proposition_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:18:45.223292+00:00
-- url     : https://prove2.me/theorems/847c75e1-1734-5d5b-a5ca-14afa11248b5
-- title:
--   Proposition 3.1 — the baseline latency contest has a unique symmetric pure-strategy Nash equilibrium, with k* > 0
-- statement:
--   Proposition 3.1 (arXiv:2512.10094v3, p. 10). Let $N\ge3$, $V>0$ and let $C$ satisfy Assumption 1. There exists a unique symmetric pure-strategy Nash equilibrium of the baseline contest, and in it each trader chooses investment level $k^*>0$.
--
--   Differences from the source:
--   - generalization: Assumption 1 (p. 9) also requires 'if C is not linear, then C'(0) is sufficiently small' → IsLatencyCost: only bullets 1-2 (C ≥ 0 on [0,∞), twice differentiable, strictly increasing, convex, log-convex C'); reason: the third bullet is never quantified and the proofs (PDF 33-39) do not use it; every cost satisfying all of Assumption 1 satisfies bullets 1-2, so the paper's statement is the special case
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
--   - encoding: C : R+ → R+, twice differentiable → C : ℝ → ℝ with every condition stated on [0, ∞) and derivatives within [0, ∞) (one-sided at 0); reason: only the values of C on [0, ∞) enter the payoffs and the equilibrium conditions; same instances
--   - encoding: pure-strategy Nash equilibrium → IsPureNE on the strategy set [0, ∞): no profitable unilateral deviation to any effort ≥ 0; reason: standard definition; global best response, as the paper's k_i ≥ 0 strategy space requires
-- source:
--   arXiv:2512.10094v3, Proposition 3.1, p. 10

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_bd.hex_62.Def_TimePriorityAuction_IsLatencyCost
import Definitions.hex_b2.hex_24.Def_TimePriorityAuction_baselinePayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Proposition 3.1** (arXiv:2512.10094v3, p. 10). The baseline latency contest has a unique
symmetric pure-strategy Nash equilibrium, and in it each trader invests `k* > 0`. -/
theorem proposition_3_1 (N : ℕ) (hN : 3 ≤ N) (V : ℝ) (hV : 0 < V) (C : ℝ → ℝ)
    (hC : IsLatencyCost C) :
    (∃! k : ℝ, IsSymBaselineNE N V C k) ∧ ∀ k : ℝ, IsSymBaselineNE N V C k → 0 < k := by sorry

end TimePriorityAuction

-- Prove2me | Theorems.hex_be.hex_d3.Thm_StationaryBipMatching_bg_rule_measurable
-- name    : StationaryBipMatching.bg_rule_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T04:41:35.832947+00:00
-- url     : https://prove2.me/theorems/bed3dd7d-a282-583b-afb8-8bc1fcd8ff8b
-- title:
--   Balanced Greedy decisions are measurable
-- statement:
--   For every market, every LP solution $x$, all parameters $\varepsilon, \varepsilon'$, every arriving type $j$, every list $L$ of available nodes and every possible output $o$, the set of uniform sequences $u$ on which Balanced Greedy outputs $o$ is measurable.
--
--   This is the measurability hypothesis needed to show that the Balanced Greedy policy is admissible.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, Improved Approximations for Stationary Bipartite Matching: Beyond Probabilistic Independence, arXiv:2411.08218v1, Algorithm 2 (p. 13)

import Definitions.hex_0a.hex_d9.Def_StationaryBipMatching_BalancedGreedy

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Each decision of Balanced Greedy is a measurable function of the uniforms. -/
theorem bg_rule_measurable {m k : ℕ} (M : Market m k) (x : LPSol m k) (ε ε' : ℝ) (j : Fin k)
    (L : List (ℕ × Fin m)) (o : Option ℕ) :
    MeasurableSet {u : ℕ → ℝ | M.bgRule x ε ε' j L u = o} := by sorry

end StationaryBipMatching

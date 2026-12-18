-- Prove2me | Theorems.hex_b4.hex_c1.Thm_StationaryBipMatching_proposal_rule_measurable
-- name    : StationaryBipMatching.proposal_rule_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:47:13.695677+00:00
-- url     : https://prove2.me/theorems/b4c14bea-d178-595b-b0e2-f9ee193cdac8
-- title:
--   Correlated-proposal decisions are measurable in the uniforms
-- statement:
--   Fix an instance $M$, proposal probabilities $p_{i,j}$, an online type $j$ and a list $L$ of available offline nodes. The correlated-proposal rule sorts $L$ by decreasing reward $r_{i,j}$, runs Srinivasan's pivotal sampling on the vector of proposal probabilities using the fresh uniforms, and matches $j$ to the first proposer. For every possible answer $o$ (an offline identity or none), the set of uniform streams $u\in\mathbb R^{\mathbb N}$ on which the rule answers $o$ is measurable.
--
--   Together with the admissibility of rule-induced policies, this shows that Algorithms 1 and 3 are admissible policies.
-- source:
--   AmaniHamedani, Aouad, Pollner, Saberi, arXiv:2411.08218v1, Section 2.2 (p. 6, pivotal sampling) and Algorithm 1 (p. 6), Algorithm 3 (p. 43).

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory
open scoped ENNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- Each decision of the correlated-proposal rule (pivotal sampling on the fresh uniforms) is a
measurable function of the uniforms. -/
theorem proposal_rule_measurable {m k : ℕ} (M : Market m k) (p : Fin m → Fin k → ℝ)
    (j : Fin k) (L : List (ℕ × Fin m)) (o : Option ℕ) :
    MeasurableSet {u : ℕ → ℝ | M.proposalRule p j L u = o} := by sorry

end StationaryBipMatching

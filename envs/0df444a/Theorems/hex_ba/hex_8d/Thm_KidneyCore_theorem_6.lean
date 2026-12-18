-- Prove2me | Theorems.hex_ba.hex_8d.Thm_KidneyCore_theorem_6
-- name    : KidneyCore.theorem_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:34:25.87662+00:00
-- url     : https://prove2.me/theorems/ba8dc569-bdf6-5fdc-87f3-f2bcdcaed998
-- title:
--   Theorem 6 — weak-core existence for binary assignment valuations
-- statement:
--   Every finite indivisible-goods economy in which each agent has its own binary assignment valuation has a weak-core allocation: no nonempty coalition can repartition exactly its original endowment and strictly improve every member.
--
--   Differences from the source:
--   - encoding: real-valued binary assignment valuations → natural-valued maximum matching cardinalities; reason: every binary assignment value is an integer and the natural embedding into the reals preserves all strict comparisons.
-- source:
--   arXiv:2602.10725v2, Theorem 6

import Definitions.hex_ee.hex_7d.Def_KidneyCore_IsBinaryAssignmentValuation

namespace KidneyCore

/-- Theorem 6, arXiv:2602.10725v2, p. 28: every finite indivisible-goods economy of binary
assignment valuations has a weak-core allocation. -/
theorem theorem_6 {Agent Good : Type*} [Fintype Agent] [Fintype Good]
    [DecidableEq Agent] [DecidableEq Good]
    (owner : Good → Agent) (value : Agent → Finset Good → ℕ)
    (hbinary : ∀ i, IsBinaryAssignmentValuation (value i)) :
    ∃ x : GoodsAllocation Agent Good, InGoodsWeakCore owner value x := by sorry

end KidneyCore

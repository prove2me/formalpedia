-- Prove2me | Theorems.hex_d8.hex_75.Thm_DynThreshRD_sparse_forced_returns
-- name    : DynThreshRD.sparse_forced_returns
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:49.133806+00:00
-- url     : https://prove2.me/theorems/d8750f7b-868a-538b-bd07-fe887a0ae1ed
-- title:
--   Conditional joint return law under either forced action
-- statement:
--   For the one-visit model, at any period, history, forced running value and forced action, the joint law of discounted outcomes and treatments equals the explicit mark-return law. In particular, it is constant in the forced running value, including for interventions of zero observational probability.
-- source:
--   Counterexample to Ghosh–Wager, https://arxiv.org/pdf/2512.15244v2, Theorem 5 and Lemma C.5; evaluation of the conditional moments in Assumptions 4–6.

import Definitions.hex_87.hex_09.Def_DynThreshRD_SparseReturnLaw
open MeasureTheory ProbabilityTheory

namespace DynThreshRD
open SparseDesign in
theorem sparse_forced_returns (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    (forcedLaw model 0 t s z a).map (returns t) = returnLaw t s a := by sorry
end DynThreshRD

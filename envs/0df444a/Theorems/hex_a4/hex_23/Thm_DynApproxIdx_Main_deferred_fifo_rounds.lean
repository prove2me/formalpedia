-- Prove2me | Theorems.hex_a4.hex_23.Thm_DynApproxIdx_Main_deferred_fifo_rounds
-- name    : DynApproxIdx.Main.deferred_fifo_rounds
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:18:00.08542+00:00
-- url     : https://prove2.me/theorems/a423f9a3-c12a-547e-9760-124ef794a126
-- title:
--   The FIFO scheduler generates snapshot edits on demand and buffers only external edits
-- statement:
--   A phase can start with one zero cursor and an empty edit queue. Each service round generates at most its quota of snapshot jobs directly from the frozen indexed text, then serves external edit arrivals in FIFO order. The concrete generated batch is exactly the official replayQueues increment and its remaining logical workload is the ungenerated snapshot suffix followed by the stored edits. At most r external edits are buffered after r rounds; creating the phase does not materialize its snapshot script.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Appendix A, scheduling of initial insertions, unpadding and background updates. These executable cursor formulas implement the FIFO schedule without an upfront copy.

import Definitions.hex_e3.hex_22.Def_DynApproxIdx_Main_DeferredFIFO

namespace DynApproxIdx.Main

theorem deferred_fifo_rounds (k : ℕ) (σ : List Op) (u cap r : ℕ) :
    let T := textAt σ u
    let z := deferredQueue k σ u cap r
    let service := phaseService k σ u cap r
    let arrivals := releasedEdit σ[u+r]?
    let batch := z.issue k T service arrivals
    z.cursor ≤ snapshotJobs k T ∧ z.edits.length ≤ r ∧
    (replayQueues k σ u cap r).2 = (snapshotScript k T).drop z.cursor ++ z.edits ∧
    (replayQueues k σ u cap (r+1)).1 = (replayQueues k σ u cap r).1 ++ batch ∧
    batch.length ≤ service ∧ service ≤ cap := by sorry

end DynApproxIdx.Main

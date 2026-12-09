-- Prove2me | Theorems.hex_b8.hex_0c.Thm_DynApproxIdx_Main_native_fifo_lane_round
-- name    : DynApproxIdx.Main.native_fifo_lane_round
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:43.804391+00:00
-- url     : https://prove2.me/theorems/b80c6eb3-7f4d-59e7-87d4-52acc63de1ea
-- title:
--   Preservation of both native source banks across one external edit or query
-- statement:
--   Execute one external edit or query from a reachable native input boundary whose clock, FIFO and two source banks represent their online controller. Whenever this operation returns, the two banks and edit queue represent the updated controller, including a possible rotation or a suspended background initializer. If the canonical virtual histories finish on the matched tape, the single physical operation reaches its next external read.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Local physical obligations for the qualitative lane-refinement theorem.

import Definitions.hex_5d.hex_f3.Def_DynApproxIdx_Main_NativeLaneBoundary

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_lane_round (c : ℝ) (e cap : ℕ) (hc : 1<c) (flush : Flushes cap) (linked : LinkedProgramSpec) (scan : OracleScanSpec) (source : StreamingJobStepSpec)
    (ingress : ReplayIngressSpec) (clock : PhaseClockSpec) (queue : QueueBankKernelSpec) (frozen : FrozenSnapshotSpec) (sweep : RetirementBankSpec) :
    LaneKernels c e cap @LaneRound := by sorry

end DynApproxIdx.Main

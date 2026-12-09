-- Prove2me | Theorems.hex_a8.hex_52.Thm_DynApproxIdx_Main_frozen_snapshot_worker_before_service
-- name    : DynApproxIdx.Main.frozen_snapshot_worker_before_service
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:47:55.638699+00:00
-- url     : https://prove2.me/theorems/a852b4f8-95c1-5108-aee3-a96a8d6c0e05
-- title:
--   Complete linear-space word-RAM snapshot worker meets the first replay-service deadline
-- statement:
--   Given compressed per-edit records in physical memory, the 267-instruction program produces the exact updated frozen snapshot in a random-access literal array, clears the previous snapshot and both scratch arenas, preserves all external streams and unrelated memory, and obeys a linear every-prefix space bound. With at most one arrival per prior round, its complete time fits logarithmic quotas in the first half of the new phase.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Fully instantiated snapshot worker for the two-phase FIFO rebuilding schedule.

import Definitions.hex_c4.hex_03.Def_DynApproxIdx_Main_FrozenSnapshotRAM

namespace DynApproxIdx.Main

theorem frozen_snapshot_worker_before_service (hierarchy : SnapshotTreeLevelsSpec) (merge : SnapshotTreePairSpec)
    (sem : ∀ (T : List ℕ) (ops : List Op),
      TextScan.materialize T ops=ops.foldl (fun t o=>o.apply t) T ∧
      ∀ f∈TextScan.levels (Nat.clog 2 ops.length) (TextScan.editPlans T.length ops), TextScan.consumed f ≤ T.length) :
    FrozenSnapshotSpec := by sorry

end DynApproxIdx.Main

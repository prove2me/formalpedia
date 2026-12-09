-- Prove2me | Theorems.hex_82.hex_20.Thm_DynApproxIdx_Main_snapshot_merge_arrays_ram
-- name    : DynApproxIdx.Main.snapshot_merge_arrays_ram
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T16:12:03.977993+00:00
-- url     : https://prove2.me/theorems/82202489-c222-5298-9601-8052633a6f91
-- title:
--   Native linear-time merge of two physical snapshot-scan arrays
-- statement:
--   Two disjoint arrays contain the compressed scan records of two chronological edit groups. A finite ordinary word-RAM loop writes their exact functional composition into a third array, physically erases both inputs including unused records, and returns all three pointers and both counts. With room for disjoint arrays and signed scan counts, it takes at most 80(1+|f|+|g|) instructions. Every intermediate memory occupancy is bounded by the initial usage plus sixteen registers and at most two words per original record. Both stack-free dequeue and the optional output-append blocks have exact register and memory frames.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Linear adjacent-group composition for the balanced reconstruction of a frozen phase snapshot.

import Definitions.hex_01.hex_90.Def_DynApproxIdx_Main_SnapshotScanArrays

namespace DynApproxIdx.Main

theorem snapshot_merge_arrays_ram (hscan : SnapshotMergeRAMSpec) :
    SnapshotScanArraySpec ∧ SnapshotScanMergeSpec := by sorry

end DynApproxIdx.Main

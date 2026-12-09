-- Prove2me | Theorems.hex_8b.hex_ba.Thm_DynApproxIdx_Main_native_fifo_materialized_snapshot_at_rotation
-- name    : DynApproxIdx.Main.native_fifo_materialized_snapshot_at_rotation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:57:39.659078+00:00
-- url     : https://prove2.me/theorems/8bbaf6fd-e65a-57bb-924f-dde242a1be97
-- title:
--   A completed paused snapshot has the full bank representation needed at phase rotation
-- statement:
--   At a completed worker tick, suppose the host bank agrees with the uninterrupted snapshot outside the open log and carries all chronological arrivals inside that log. The host now contains the reconstructed literal text, empty previous text and scratch areas, the entire new frozen log, and a physically empty next open log. Every word outside the allotted regions is still zero. This applies at any completion tick, including after a worker spent further rounds paused at its final read.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical phase boundary of asynchronous native FIFO reconstruction.

import Definitions.hex_8c.hex_59.Def_DynApproxIdx_Main_NativeRotationArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_materialized_snapshot_at_rotation (worker : FrozenSnapshotSpec) (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w)
    (swapped : Bool) (old now : ℕ) (T : List ℕ) (edits initialOpen openNow : List Op)
    (current:2 ≤ now) (drift:old ≤ now+phaseLength old) (before:T.length ≤ old) (arrivals:edits.length ≤ phaseLength old)
    (oldFits:old ≤ maxLen k σ) (η : ℕ→BitVec w) (origin : Config w) (d : BankConfig w) (j : ℕ) :
    let a:=physical w swapped;let text:=edits.foldl (fun x o=>o.apply x) T;let v:=run seededSnapshot η origin j;let z:=workerView d 0
    Seed a origin T edits → Frozen a origin T edits → EditArray origin a.active a.size text.length initialOpen → Confined a origin →
    IsCompleted seededSnapshot v → (∀ i,¬inSpan a.active a.size i → d.cells (snapshotBank,i)=v.mem i) →
    EditArray z a.active a.size text.length openNow →
    Rebuilt a z text ∧ Frozen a.rotate z text openNow ∧ EditArray z a.rotate.active a.size (openNow.foldl TextScan.nextLength text.length) [] ∧ Confined a z := by sorry

end DynApproxIdx.Main

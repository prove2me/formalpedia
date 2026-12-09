-- Prove2me | Theorems.hex_62.hex_fb.Thm_DynApproxIdx_Main_native_fifo_linear_snapshot_footprint
-- name    : DynApproxIdx.Main.native_fifo_linear_snapshot_footprint
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:27:04.030992+00:00
-- url     : https://prove2.me/theorems/62fb80a2-15fa-5f00-ac0f-9c34c4ca8e5c
-- title:
--   Bound the snapshot and FIFO by the text size throughout a physical round
-- statement:
--   At any represented worker age of a regular round, the physical snapshot bank, the three FIFO words per pending edit including the current arrival, and sixteen temporary words together occupy at most 600 times one plus the current external scale. The same coefficient covers the complete worker-slice peak. It is independent of the program, the approximation threshold and the preceding phase.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Online execution of a live operation in phase replay.

import Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

theorem native_fifo_linear_snapshot_footprint (cap k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (i:ℕ) (hi:i<σ.length)
    {w:ℕ} (R:Program) (h:History w) (c:BankConfig w) (edits:List Op) :
    let p:=(onlineReplay k cap σ i).1;let n:=nAt k σ (i+1);let f:=p.frozen
    h.Launch k σ f p.baseSize → ∀ age, h.AtAge R p.baseSize age f edits c → edits.length≤p.age+1 →
    (bankKeys c snapshotBank).card+3*(p.queue.edits.length+1)+16≤600*(1+n) ∧
    147+4*f.base.length+7*f.logRev.length+45*(2^Nat.clog 2 f.logRev.length)+7*edits.length+1+3*(p.queue.edits.length+1)+16≤600*(1+n) := by sorry
end DynApproxIdx.Main

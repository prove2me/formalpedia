-- Prove2me | Theorems.hex_65.hex_a5.Thm_DynApproxIdx_Main_native_fifo_unallocated_lane_is_fresh
-- name    : DynApproxIdx.Main.native_fifo_unallocated_lane_is_fresh
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:07:08.077792+00:00
-- url     : https://prove2.me/theorems/65a5d2d3-6e5f-5d83-b1f0-f73ca6068cbc
-- title:
--   Future FIFO lanes have consumed no virtual coin words
-- statement:
--   Every future source lane has zero consumed words at each actual physical position. This holds for arbitrary matched tapes and for every host instruction, including the first position and role changes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical lane rotation and the signed address model.

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_unallocated_lane_is_fresh (scan : OracleScanSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last w : ℕ)
    (ω v : ℕ→BitVec w) (paired:DemandMatches (demand R cap slice k σ last w) ω v) :
    let L:=program R cap slice;let init:=initialCursor w k;let tick:=hostTick L (σ.map Op.words) last ω
    let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) init v r).seen
    ∀ t id,max 1 (tick^[t] init).operation < id → seen (tick^[t] init).machine.cpu.coinPos id=0 := by sorry

end DynApproxIdx.Main

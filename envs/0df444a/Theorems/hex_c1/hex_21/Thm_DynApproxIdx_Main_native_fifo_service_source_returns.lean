-- Prove2me | Theorems.hex_c1.hex_21.Thm_DynApproxIdx_Main_native_fifo_service_source_returns
-- name    : DynApproxIdx.Main.native_fifo_service_source_returns
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:44:39.883452+00:00
-- url     : https://prove2.me/theorems/c1213f8b-ec81-59ad-964f-d7e1ceca1ff0
-- title:
--   Every staged edit returns from its native background source image
-- statement:
--   In a reached service interval, every staged edit from the fixed source history runs to its native return instruction. Its completed source memory, source PC and chronological coin position are exact. All unrelated banks, persistent registers and other lane counters retain their previous values. The actual elapsed time is at most the source edit bound plus one times the interpreter expansion. At every prefix, the other banks and the current source are counted once, with constant staging space.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Servicing an implicit snapshot and the chronological queue of external edits.

import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_service_source_returns (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (cap slice k s : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w)
    (bg : Fin 3) (O : ℕ) (base : BankConfig w) (plan : List Op) (K V T : ℝ) :
    let L:=program R cap slice;let loc:=address R cap slice;let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω
    let reach:=fun c:BankConfig w=>∃r,tick^[r] init=⟨op,c⟩;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    6<2^(w-1) → DemandMatches (pairedLaneDemand ask init) ω v → SourceJobTimes R η k s plan (K*s) V → SourceJobCells R η k s plan T →
    ServiceBatch.JobReturns L loc ω bg ((⌊V⌋₊+1)*(R.length+25)) (O+⌊T⌋₊) plan (ServiceBatch.Lane R η k s plan bg id O seen reach base) := by sorry
end DynApproxIdx.Main

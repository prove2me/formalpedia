-- Prove2me | Theorems.hex_58.hex_16.Thm_DynApproxIdx_Main_native_fifo_completed_service_interval
-- name    : DynApproxIdx.Main.native_fifo_completed_service_interval
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:49:07.906625+00:00
-- url     : https://prove2.me/theorems/581606fe-1d81-53cf-834a-88fbf0845cb6
-- title:
--   Complete native service of the scheduled background transcript
-- statement:
--   On a matched pair of tapes, the reached service interval of the compiled program advances the actual background source through exactly the scheduled edits. At its first reclamation instruction the source program counter, heap and random cursor equal those of the virtual completed prefix. The other banks, stable controller registers and other lane counters retain their required values. The native time is bounded by the service quota times the cost of one simulated edit, and every intermediate cell count charges the source and other banks once.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Servicing an implicit snapshot and the chronological queue of external edits.

import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_completed_service_interval (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (cap slice k s : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w)
    (bg : Fin 3) (O : ℕ) (base : BankConfig w) (plan : List Op) (K V T : ℝ) :
    let L:=program R cap slice;let loc:=address R cap slice;let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω
    let reach:=fun c:BankConfig w=>∃r,tick^[r] init=⟨op,c⟩;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    let lane:=ServiceBatch.Lane R η k s plan bg id O seen reach base
    6<2^(w-1) → DemandMatches (pairedLaneDemand ask init) ω v → SourceJobTimes R η k s plan (K*s) V → SourceJobCells R η k s plan T →
    ∀ (text : List ℕ) (q h : ℕ) (z : DeferredQueue) (arrivals prior : List Op) (c : BankConfig w),
      ServiceBatch.Ready k text bg c z.cursor h q (z.edits++arrivals) → c.cpu.pc=loc .serve →
      max 2 (max q (max z.cursor (max (snapshotJobs k text) (h+(z.edits++arrivals).length))))<2^(w-1) →
      lane prior c → c.cells.support.card≤O+⌊T⌋₊ → prior++z.issue k text q arrivals <+: plan →
      let issued:=z.issue k text q arrivals;let next:=z.next (snapshotJobs k text) q arrivals
      ∃ t≤(29+(⌊V⌋₊+1)*(R.length+25))*q+29, let d:=bankRun L ω c t
        d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ lane (prior++issued) d ∧
        ServiceBatch.Ready k text bg d next.cursor (h+((z.edits++arrivals).length-next.edits.length)) (q-issued.length) next.edits ∧
        ∀j≤t,¬BankCompleted L (bankRun L ω c j) ∧ (bankRun L ω c j).cells.support.card≤O+⌊T⌋₊+3 := by sorry
end DynApproxIdx.Main

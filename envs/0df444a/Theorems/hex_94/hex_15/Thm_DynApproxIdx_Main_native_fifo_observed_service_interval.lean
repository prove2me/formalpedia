-- Prove2me | Theorems.hex_94.hex_15.Thm_DynApproxIdx_Main_native_fifo_observed_service_interval
-- name    : DynApproxIdx.Main.native_fifo_observed_service_interval
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:10:47.445597+00:00
-- url     : https://prove2.me/theorems/9415a0b3-e22f-5e95-8d37-44094b6561f6
-- title:
--   A later native read forces all issued background edits to finish
-- statement:
--   If the compiled machine reaches an external read after entering the service loop, every edit that the loop actually issues finishes on its matched virtual tape. At the sweep entry the source memory, program counter, and random cursor equal those of the issued prefix. Other lanes retain their counters and the FIFO contains exactly the remaining edits. No termination or resource hypothesis is imposed on the unused suffix of the background script.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Servicing an implicit snapshot and the chronological queue of external edits.

import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_observed_service_interval (core : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec)
    (R : Program) (cap slice k s : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w)
    (bg : Fin 3) (O : ℕ) (base : BankConfig w) (plan : List Op) :
    let L:=program R cap slice;let loc:=address R cap slice;let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k
    let seen:=fun r=>(virtualLanes ask init v r).seen;let tick:=hostTick L (σ.map Op.words) last ω
    let reach:=fun c:BankConfig w=>∃r,tick^[r] init=⟨op,c⟩;let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    let lane:=ServiceBatch.Lane R η k s plan bg id O seen reach base
    6<2^(w-1) → DemandMatches (pairedLaneDemand ask init) ω v →
    ∀ (text : List ℕ) (q h : ℕ) (z : DeferredQueue) (arrivals prior : List Op) (c : BankConfig w),
      ServiceBatch.Ready k text bg c z.cursor h q (z.edits++arrivals) → c.cpu.pc=loc .serve →
      max 2 (max q (max z.cursor (max (snapshotJobs k text) (h+(z.edits++arrivals).length))))<2^(w-1) →
      lane prior c → (∃ h,BankCompleted L (bankRun L ω c h)) → prior++z.issue k text q arrivals <+: plan →
      let issued:=z.issue k text q arrivals;let next:=z.next (snapshotJobs k text) q arrivals
      ∃ t, let d:=bankRun L ω c t
        d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ lane (prior++issued) d ∧
        ServiceBatch.Ready k text bg d next.cursor (h+((z.edits++arrivals).length-next.edits.length)) (q-issued.length) next.edits ∧
        (∀j≤t,¬BankCompleted L (bankRun L ω c j)) ∧ ∃ n,BankCompleted L (bankRun L ω d n) := by sorry
end DynApproxIdx.Main

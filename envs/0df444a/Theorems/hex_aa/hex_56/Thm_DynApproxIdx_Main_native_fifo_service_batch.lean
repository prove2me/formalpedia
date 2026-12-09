-- Prove2me | Theorems.hex_aa.hex_56.Thm_DynApproxIdx_Main_native_fifo_service_batch
-- name    : DynApproxIdx.Main.native_fifo_service_batch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:37:24.727826+00:00
-- url     : https://prove2.me/theorems/aa56671d-1175-5c69-83c7-ebf8afb04fde
-- title:
--   Execute a complete background service interval on the native FIFO machine
-- statement:
--   From a represented snapshot and FIFO, physical service dispatch and terminating background jobs execute exactly the edit sequence prescribed by the deferred queue. The final physical cursor, three-bank FIFO, remaining credit and source invariant agree with the abstract next queue. With at most J ticks per background job, the interval reaches reclamation in at most (29+J) times the number of issued edits plus 29 ticks. Staging adds at most three cells at any point in the whole interval. The indexed letters are recovered directly from the actual two-word records produced by the frozen snapshot worker.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Servicing an implicit snapshot and the chronological queue of external edits.

import Definitions.hex_c1.hex_6e.Def_DynApproxIdx_Main_NativeServiceBatch

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_service_batch :
    (∀ (w : ℕ) (d : BankConfig w) (source : Config w) (a span : ℕ) (T : List ℕ),
      (∀ j,d.cells (snapshotBank,j)=source.mem j) → d.cpu.mem Reg.nextText=BitVec.ofNat w a →
      ScanSlot source a span (T.map TextScan.emit) → a+2*T.length+2<2^w → ∀ j<T.length,
      d.cells (snapshotBank,(d.cpu.mem Reg.nextText+BitVec.ofNat w (2*j+2)).toNat)=BitVec.ofNat w (T[j]?.getD 0)) ∧
    (ServiceBatch.PhysicalDispatch → ∀ (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (k : ℕ) (T : List ℕ) (bg : Fin 3)
      (plan : List Op) (P : List Op→BankConfig w→Prop) (J B : ℕ),let L:=program R cap slice;let loc:=address R cap slice
      ServiceBatch.JobReturns L loc ω bg J B plan P → ∀ (q h : ℕ) (z : DeferredQueue) (arrivals prior : List Op) (c : BankConfig w),
      ServiceBatch.Ready k T bg c z.cursor h q (z.edits++arrivals) → c.cpu.pc=loc .serve →
      max 2 (max q (max z.cursor (max (snapshotJobs k T) (h+(z.edits++arrivals).length))))<2^(w-1) →
      P prior c → c.cpu.input=[] → c.cells.support.card≤B → prior++z.issue k T q arrivals <+: plan →
      let issued:=z.issue k T q arrivals;let next:=z.next (snapshotJobs k T) q arrivals
      ∃ t≤(29+J)*issued.length+29,let d:=bankRun L ω c t;d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧
        ServiceBatch.Ready k T bg d next.cursor (h+((z.edits++arrivals).length-next.edits.length)) (q-issued.length) next.edits ∧
        (∃ start,P (prior++issued) start ∧ d.cells=start.cells ∧ d.cpu.coinPos=start.cpu.coinPos ∧ d.cpu.input=start.cpu.input ∧ d.cpu.output=start.cpu.output ∧ ∀ r≠Reg.tmp,d.cpu.mem r=start.cpu.mem r) ∧
        ∀ j≤t,(bankRun L ω c j).cells.support.card≤B+3) := by sorry
end DynApproxIdx.Main

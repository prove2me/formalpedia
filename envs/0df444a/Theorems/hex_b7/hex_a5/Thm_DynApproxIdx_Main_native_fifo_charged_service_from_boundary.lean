-- Prove2me | Theorems.hex_b7.hex_a5.Thm_DynApproxIdx_Main_native_fifo_charged_service_from_boundary
-- name    : DynApproxIdx.Main.native_fifo_charged_service_from_boundary
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:30:08.796466+00:00
-- url     : https://prove2.me/theorems/b7a50af8-0c6c-5853-8145-70a2042fa4b8
-- title:
--   Execute the funded FIFO transcript from the reached physical service boundary
-- statement:
--   From the represented physical service boundary, execute the entire funded background service interval. The output contains the exact hardware marks, source bank, random counters and ready FIFO for all issued edits. Every prefix charges each current source budget once, the exact remaining retirement, and a linear amount for the worker and queue.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Online execution of a live operation in phase replay.

import Definitions.hex_a5.hex_ed.Def_DynApproxIdx_Main_NativeOperationServiceBoundary
import Definitions.hex_19.hex_9f.Def_DynApproxIdx_Main_NativeBatchLane

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO DynApproxIdx.Main.NativeFIFO.SnapshotArenas

theorem native_fifo_charged_service_from_boundary (core:StreamingJobStepSpec) (jobs:StreamingJobRunSpec) (linked:LinkedProgramSpec) (scan:OracleScanSpec)
    (R:Program) (cap slice k:ℕ) (flush:Flushes cap) (hk:1≤k) (σ:List Op) (valid:ValidSeq σ) (last i:ℕ)
    (o:Op) (got:σ[i]?=some o) {w:ℕ} (width:cap+2*maxLen k σ+20<2^(w-1)) (ω v:ℕ→BitVec w)
    (st c:BankConfig w) (before:ℕ) (K V S T:ℝ) :
    let op:=i+1;let L:=program R cap slice;let loc:=address R cap slice;let A:=liveScript k σ op;let B:=backgroundScript k σ op
    let ask:=oracle R cap slice k σ last w;let init:=initialCursor w k;let seen:=fun r=>(virtualLanes ask init v r).seen
    let reach:=fun d:BankConfig w=>∃r,(hostTick L (σ.map Op.words) last ω)^[r] init=⟨op,d⟩
    let p:=onlineReplay k cap σ i;let ctl:=p.1;let bg:=ctl.roles.background;let size:=prefixSize k σ B.start;let liveSize:=prefixSize k σ A.start
    let η:=laneWords B.tag v;let O:=otherBankCells c bg.val;let lane:=ServiceBatch.Lane R η k size B.history bg B.tag O seen reach c
    let svc:=ctl.quota cap;let ar:=releasedEdit (some o);let prior:=p.2.background;let z:=ctl.queue
    let issued:=ctl.issue k cap o;let next:=z.next (snapshotJobs k ctl.frozen.view) svc ar
    let m:=retiredCells L ω k σ B.start;let old:=m-sweptSlots m (phaseLength ctl.baseSize) ctl.age
    DemandMatches (demand R cap slice k σ last w) ω v → bankStart L ω [k] (σ.map Op.words) op=some st →
    bankRun L ω st before=c → reach c → ServiceBoundary R cap slice k σ last i ω v o c →
    c.cpu.pc=loc .serve → c.cpu.mem Reg.initReady=1 →
    SourceJobTimes R η k size B.history (K*size) V → SourceJobCells R η k size B.history T →
    SourceJobCells R (laneWords A.tag v) k liveSize A.history S →
    ∃ head ticks,head+(z.edits++ar).length=(ctl.logRev.reverse++ar).length ∧
      ticks≤(29+(⌊V⌋₊+1)*(R.length+25))*cap+29 ∧ let d:=bankRun L ω c ticks
      d.cpu.pc=loc .sweep ∧ d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ lane (prior++issued) d ∧
      ServiceBatch.Ready k ctl.frozen.view bg d next.cursor (head+((z.edits++ar).length-next.edits.length)) (svc-issued.length) next.edits ∧
      (∀j≤ticks,¬BankCompleted L (bankRun L ω c j) ∧ (bankRun L ω c j).cells.support.card≤O+⌊T⌋₊+3) ∧
      O+⌊T⌋₊+3≤600*(1+nAt k σ op)+⌊S⌋₊+⌊T⌋₊+old := by sorry
end DynApproxIdx.Main

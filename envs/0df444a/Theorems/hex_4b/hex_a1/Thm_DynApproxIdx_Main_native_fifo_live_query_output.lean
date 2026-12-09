-- Prove2me | Theorems.hex_4b.hex_a1.Thm_DynApproxIdx_Main_native_fifo_live_query_output
-- name    : DynApproxIdx.Main.native_fifo_live_query_output
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T18:40:46.852905+00:00
-- url     : https://prove2.me/theorems/4ba189f5-fb07-53e1-8aee-0be4b425f6a4
-- title:
--   All-tape query output of the live image from the external input boundary
-- statement:
--   Feed an arbitrary encoded pattern query to the finite FIFO supervisor at its external read. Assume the selected bank represents the source query state and the physical tape agrees with the source at its successive coin instructions. If the external operation finishes, the source query finishes and its output is exactly the additional output of the supervisor. The source bank is selected in at most seventeen ticks, and $n$ source instructions complete within $(n+1)(|R|+25)$ further ticks. The physical output then remains fixed for the entire rest of the operation, including every background source job, snapshot operation, sweep, rotation, and any silent divergence. The implication applies to every tape, without a prior assumption that source operations terminate.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Full live-query behavior of the concrete two-phase FIFO supervisor, starting at its actual input boundary.

import Definitions.hex_25.hex_9a.Def_DynApproxIdx_Main_NativeReplayTrace

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_live_query_output (linked : LinkedProgramSpec) (ingress : ReplayIngressSpec)
    (oneStep : StreamingJobStepSpec) (jobs : StreamingJobRunSpec) (R : Program) (cap slice : ℕ) (b : Fin 3) :
    let L:=program R cap slice;let loc:=address R cap slice;
    ∀ (w : ℕ) (ω η : ℕ→BitVec w) (c : BankConfig w) (s : Config w) (κ : QKind) (pat : List ℕ),
      6 < 2^(w-1) → pat.length+1 < 2^(w-1) → c.cpu.pc=loc .waitInput →
      c.cpu.input=(.qry κ pat : Op).words → s.input=(.qry κ pat : Op).words → c.cpu.mem Reg.live=BitVec.ofNat w b.val →
      c.cpu.mem Reg.booting=0 → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      SourcePCMarks c (sourceMarks R b) R.length s.pc → (∀ a,c.cells (b.val,a)=s.mem a) →
      (∀ i z,R[(run R η s i).pc]?=some (.coin z) → ω (c.cpu.coinPos+((run R η s i).coinPos-s.coinPos))=η (run R η s i).coinPos) →
      ∀ done,bankComplete L ω c=some done → ∃ v,complete R η s=some v ∧
        done.cpu.output=c.cpu.output++v.output.drop s.output.length ∧
        ∃ readTicks sourceTicks finishTicks,readTicks ≤ 17 ∧ sourceTicks ≤ (finishTicks+1)*(R.length+25) ∧
          v=run R η s finishTicks ∧ IsCompleted R v ∧
          (∀ i<finishTicks,¬IsCompleted R (run R η s i)) ∧
          (bankRun L ω c readTicks).cpu.pc=loc (.liveImage b) ∧
          (bankRun L ω c (readTicks+sourceTicks)).cpu.pc=loc .liveDone ∧
          ∀ j,(bankRun L ω c (readTicks+sourceTicks+j)).cpu.output=done.cpu.output := by sorry

end DynApproxIdx.Main

-- Prove2me | Theorems.hex_4e.hex_7a.Thm_DynApproxIdx_Main_native_fifo_completed_live_interval
-- name    : DynApproxIdx.Main.native_fifo_completed_live_interval
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:02:48.054016+00:00
-- url     : https://prove2.me/theorems/4e7a5f16-e76f-5caa-b872-139f141b5341
-- title:
--   The full live operation agrees with its actual source lane
-- statement:
--   When either a staged virtual operation finishes or its native host later reaches an external read, the two runs agree at the return from the live source. This includes all random tapes, all three choices of live bank, streamed queries with unread pattern words and edits. The host appends exactly the source output, advances exactly its live coin counter, and preserves every other bank and virtual lane. The native time is bounded by the first completed source time times the interpreter expansion, and every native memory prefix charges one source configuration.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Online execution of a live operation in phase replay.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_completed_live_interval (linked : LinkedProgramSpec) (scan : OracleScanSpec) (oneStep : StreamingJobStepSpec)
    (jobs : StreamingJobRunSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last op : ℕ) (bankId : Fin 3) {w : ℕ} (ω v : ℕ→BitVec w)
    (paired:DemandMatches (demand R cap slice k σ last w) ω v) (c : BankConfig w) (s : Config w) (header : List ℕ)
    (reached:∃ r,(hostTick (program R cap slice) (σ.map Op.words) last ω)^[r] (initialCursor w k)=⟨op,c⟩)
    (wide:6 < 2^(w-1)) (pc:c.cpu.pc=address R cap slice .runLive) (fitInput:c.cpu.input.length+1<2^(w-1)) (role:c.cpu.mem Reg.live=BitVec.ofNat w bankId.val)
    (one:c.cpu.mem 4=1) (zero:c.cpu.mem 5=0) (marks:SourcePCMarks c (sourceMarks R bankId) R.length s.pc)
    (word:JobInput c s header) (bank:∀ a,c.cells (bankId.val,a)=s.mem a)
    (count:(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v c.cpu.coinPos).seen (liveScript k σ op).tag=s.coinPos)
    (fin:(∃ y,complete R (laneWords (liveScript k σ op).tag v) s=some y) ∨ (∃ j,BankCompleted (program R cap slice) (bankRun (program R cap slice) ω c j))) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen;
    ∃ t y,let d:=bankRun L ω c t;d.cpu.pc=loc .liveDone ∧ d.cpu.input=[] ∧ complete R (laneWords (liveScript k σ op).tag v) s=some y ∧ IsCompleted R y ∧
      d.cpu.output=c.cpu.output++y.output.drop s.output.length ∧ SourcePCMarks d (sourceMarks R bankId) R.length y.pc ∧
      (∀ a,d.cells (bankId.val,a)=y.mem a) ∧ (∀ b≠bankId.val,∀ a,d.cells (b,a)=c.cells (b,a)) ∧ (∀ i,2 ≤ i → (i<16 ∨ 22 ≤ i) → i≠24 → (i<sourceMarks R bankId ∨ sourceMarks R bankId+R.length ≤ i) → d.cpu.mem i=c.cpu.mem i) ∧
      seen d.cpu.coinPos (liveScript k σ op).tag=y.coinPos ∧ (∀ b≠(liveScript k σ op).tag,seen d.cpu.coinPos b=seen c.cpu.coinPos b) ∧ (∀ u ≤ t,¬BankCompleted L (bankRun L ω c u)) ∧ d.cpu.coinPos=c.cpu.coinPos+(y.coinPos-s.coinPos) ∧ (∃ h,(hostTick L (σ.map Op.words) last ω)^[h] (initialCursor w k)=⟨op,d⟩) ∧ ∃ n : ℕ,y=run R (laneWords (liveScript k σ op).tag v) s n ∧ (n:ℕ∞)=time R (laneWords (liveScript k σ op).tag v) s ∧
        t≤5+(n+1)*(R.length+25) ∧ ∀j≤t,∃ i≤n,((bankRun L ω c j).cells.support.card:ℕ∞)≤
          (otherBankCells c bankId.val:ℕ∞)+usedCells (run R (laneWords (liveScript k σ op).tag v) s i)+5 := by sorry
end DynApproxIdx.Main

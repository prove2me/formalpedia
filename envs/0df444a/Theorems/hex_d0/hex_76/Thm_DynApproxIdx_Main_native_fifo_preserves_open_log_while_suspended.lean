-- Prove2me | Theorems.hex_d0.hex_76.Thm_DynApproxIdx_Main_native_fifo_preserves_open_log_while_suspended
-- name    : DynApproxIdx.Main.native_fifo_preserves_open_log_while_suspended
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:48:30.2049+00:00
-- url     : https://prove2.me/theorems/d076201d-876f-5861-8d42-387eb3eee060
-- title:
--   A native snapshot slice preserves every incoming edit while reconstruction is suspended
-- statement:
--   A real bounded slice of the native FIFO worker resumes from its saved PC after arrivals have modified the separate open log. It agrees with the uninterrupted snapshot computation outside that log, preserves the complete current edit array, and reaches the initializer dispatcher. The exact prefix resident bound adds at most seven physical words per open edit to the underlying worker occupation and accounts for other banks independently.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Exact interruption safety under asynchronous arrivals for the native scanner.

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_preserves_open_log_while_suspended (linked : LinkedProgramSpec) (core : SourceCoroutineSpec) (R : Program) (cap slice : ℕ)
    (k w : ℕ) (σ : List Op) (wide:12*widthReq k σ ≤ w) (swapped : Bool) (old now : ℕ) (T : List ℕ)
    (edits openEdits : List Op) (current:2 ≤ now) (oldFits:old ≤ maxLen k σ) (nowFits:now ≤ maxLen k σ)
    (arrivals:edits.length ≤ phaseLength old) (ω η : ℕ→BitVec w) (origin : Config w) (c : BankConfig w)
    (j n quota service logLength : ℕ) (ready : Bool) :
    let L:=program R cap slice;let loc:=address R cap slice;let a:=physical w swapped
    let v:=run seededSnapshot η origin;let deadline:=((phaseLength now+1)/2)*(131072*(1+Nat.clog 2 now))
    Seed a origin T edits → j+n ≤ deadline → (v j).input=[] →
    (∀ i<n,jobRunning seededSnapshot (v (j+i))) → IsCompleted seededSnapshot (v (j+n)) →
    c.cpu.pc=loc .workSlice → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
    c.cpu.mem Reg.workReady=(if ready then 1 else 0) → c.cpu.mem Reg.workQuota=BitVec.ofNat w quota →
    c.cpu.mem Reg.service=BitVec.ofNat w service → quota+service+2<2^(w-1) →
    SourcePCMarks c (workerMarks R) seededSnapshot.length (v j).pc →
    (∀ i,¬inSpan a.active a.size i → c.cells (snapshotBank,i)=(v j).mem i) →
    EditArray (workerView c 0) a.active a.size logLength openEdits →
    let executed:=if ready then 0 else if service=0 then min n quota else n
    let completed:=ready || decide (n<quota ∨ service≠0)
    ∃ ticks,ticks ≤ 300*(executed+2) ∧ let d:=bankRun L ω c ticks;
      d.cpu.pc=loc .initSlice ∧ d.cpu.mem Reg.workReady=(if completed then 1 else 0) ∧
      SourcePCMarks d (workerMarks R) seededSnapshot.length (v (j+executed)).pc ∧
      (∀ i,d.cells (snapshotBank,i)=if inSpan a.active a.size i then c.cells (snapshotBank,i) else (v (j+executed)).mem i) ∧
      EditArray (workerView d 0) a.active a.size logLength openEdits ∧
      (∀ b≠snapshotBank,∀ i,d.cells (b,i)=c.cells (b,i)) ∧
      (∀ i,2 ≤ i → i≠Reg.tmp → i≠Reg.remaining → i≠Reg.workReady →
        (i<workerMarks R ∨ workerMarks R+seededSnapshot.length ≤ i) →d.cpu.mem i=c.cpu.mem i) ∧
      d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
      (∀ t ≤ ticks,¬BankCompleted L (bankRun L ω c t)) ∧
      ∀ t ≤ ticks,∃ i ≤ executed, ((bankRun L ω c t).cells.support.card:ℕ∞) ≤
        (otherBankCells c snapshotBank:ℕ∞)+usedCells (v (j+i))+(7*openEdits.length+1:ℕ) := by sorry

end DynApproxIdx.Main

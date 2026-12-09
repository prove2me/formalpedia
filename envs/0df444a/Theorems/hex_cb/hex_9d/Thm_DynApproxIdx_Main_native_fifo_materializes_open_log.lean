-- Prove2me | Theorems.hex_cb.hex_9d.Thm_DynApproxIdx_Main_native_fifo_materializes_open_log
-- name    : DynApproxIdx.Main.native_fifo_materializes_open_log
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:24.305955+00:00
-- url     : https://prove2.me/theorems/cb9d0d33-b773-5a90-a555-d9b69dc247e4
-- title:
--   Incoming native edits extend the physical open snapshot log
-- statement:
--   The finite ingestion block appends exactly the seven-word representation of each valid insertion or deletion using the current text length from the preceding encoded edit list. A query preserves the log. Its measured endpoint contains the complete extended physical array with a zero suffix; unrelated snapshot words retain their old values. Every instruction prefix meets the original space and control bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical scan-array invariants for the frozen FIFO worker.

import Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_materializes_open_log (linked : LinkedProgramSpec) (R : Program) (cap slice : ℕ) :
    let L:=program R cap slice;let loc:=address R cap slice;
    ∀ (w : ℕ) (ω : ℕ→BitVec w) (c : BankConfig w) (o : Op) (n base size tail : ℕ) (xs : List Op),
      let cur:=xs.foldl TextScan.nextLength n;let next:=xs++releasedEdit (some o);
      EditArray (workerView c 0) base size n xs → 7*next.length ≤ size →
      IngressParsed c o (loc .edit) (loc .query) → c.cpu.mem 3=BitVec.ofNat w (TextScan.nextLength cur o) →
      c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.two=BitVec.ofNat w 2 →
      c.cpu.mem Reg.three=BitVec.ofNat w 3 → c.cpu.mem Reg.seven=BitVec.ofNat w 7 →
      c.cpu.mem Reg.openLog=BitVec.ofNat w base → c.cpu.mem Reg.openCount=BitVec.ofNat w xs.length →
      c.cpu.mem Reg.tail=BitVec.ofNat w tail → c.cpu.mem (Reg.queueBase+2)=1 →
      1 < 2^(w-1) → base+7*xs.length+7<2^w → tail+1<2^w →
      (∀ i x,o=.ins i x → i ≤ cur) → (∀ i,o=.del i → i<cur) →
      ∃ steps,steps ≤ 40 ∧ let d:=bankRun L ω c steps;
        d.cpu.pc=loc .runLive ∧ EditArray (workerView d 0) base size n next ∧
        (∀ i,¬inSpan (base+7*xs.length) (7*(releasedEdit (some o)).length) i → d.cells (snapshotBank,i)=c.cells (snapshotBank,i)) ∧
        (∀ j ≤ steps,¬BankCompleted L (bankRun L ω c j)) ∧
        ∀ j ≤ steps,(bankRun L ω c j).cells.support.card ≤ c.cells.support.card+10 := by sorry

end DynApproxIdx.Main

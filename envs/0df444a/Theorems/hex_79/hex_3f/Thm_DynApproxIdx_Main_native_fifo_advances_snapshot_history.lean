-- Prove2me | Theorems.hex_79.hex_3f.Thm_DynApproxIdx_Main_native_fifo_advances_snapshot_history
-- name    : DynApproxIdx.Main.native_fifo_advances_snapshot_history
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:16:02.514277+00:00
-- url     : https://prove2.me/theorems/793f03cb-5ba9-5a18-87e0-b43364ef9e4f
-- title:
--   A native snapshot slice advances the saved reconstruction to its next exact phase age
-- statement:
--   One actual worker slice advances its saved program counter and every non-log memory word from the exact previous-age source step to the next-age step. The current arrival log remains intact, including while the worker is suspended. The result gives the memory bound at every native tick and the paid logarithmic quota bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical and semantic phase invariant in Appendix A.

import Definitions.hex_88.hex_b1.Def_DynApproxIdx_Main_NativeSnapshotHistory

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_advances_snapshot_history (linked : LinkedProgramSpec) (core : SourceCoroutineSpec) (cap : ℕ) (flush : Flushes cap) (R : Program) (slice k w : ℕ)
    (σ : List Op) (wide:12*widthReq k σ ≤ w) (h : History w) (ctl : ReplayController) (edits : List Op) (ω : ℕ→BitVec w) (c : BankConfig w)
    (launch:h.Launch k σ ctl.frozen ctl.baseSize) (prior:h.AtAge R ctl.baseSize ctl.age ctl.frozen edits c) :
    let L:=program R cap slice;let loc:=address R cap slice;let q:=History.quota ctl.baseSize;let svc:=ctl.quota cap
    c.cpu.pc=loc .workSlice → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 → c.cpu.mem Reg.service=BitVec.ofNat w svc →
    q+svc+2 < 2^(w-1) → ∃ t ≤ 300*(q+2),let d:=bankRun L ω c t
      d.cpu.pc=loc .initSlice ∧ h.AtAge R ctl.baseSize (ctl.age+1) ctl.frozen edits d ∧
      (∀ b≠snapshotBank,∀ a,d.cells (b,a)=c.cells (b,a)) ∧
      (∀ r,2 ≤ r → r≠Reg.tmp → r≠Reg.remaining → r≠Reg.workReady →
        (r < workerMarks R ∨ workerMarks R+seededSnapshot.length ≤ r) → d.cpu.mem r=c.cpu.mem r) ∧
      d.cpu.input=c.cpu.input ∧ d.cpu.output=c.cpu.output ∧ d.cpu.coinPos=c.cpu.coinPos ∧
      ∀ j ≤ t,¬BankCompleted L (bankRun L ω c j) ∧
        ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c snapshotBank:ℕ∞)+
          (147+4*ctl.frozen.base.length+7*ctl.frozen.logRev.length+45*(2^Nat.clog 2 ctl.frozen.logRev.length)+7*edits.length+1:ℕ) := by sorry

end DynApproxIdx.Main

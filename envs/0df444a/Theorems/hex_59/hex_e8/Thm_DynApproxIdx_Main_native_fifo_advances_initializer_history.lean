-- Prove2me | Theorems.hex_59.hex_e8.Thm_DynApproxIdx_Main_native_fifo_advances_initializer_history
-- name    : DynApproxIdx.Main.native_fifo_advances_initializer_history
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:24:47.755668+00:00
-- url     : https://prove2.me/theorems/59e86e72-1249-580c-85fa-e5a2aef5469c
-- title:
--   Native source initialization advances its exact phase clock on every observed round
-- statement:
--   From a represented phase, the real initializer resumes or bypasses its already-ready source. It establishes the next-age input, virtual counter, bank memory and first-completion history on arbitrary matched coin tapes whenever the source or physical host returns. If the total source initialization fits the first-half allowance, that round uses at most one slice even at positive service.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical and semantic phase invariant in Appendix A.

import Definitions.hex_48.hex_8e.Def_DynApproxIdx_Main_NativePhaseBoundary

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_advances_initializer_history (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec) (R : Program) (cap : ℕ) (flush : Flushes cap)
    (slice k : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w) (ctl : ReplayController) (past : List Op) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    let tick:=hostTick L (σ.map Op.words) last ω;let reach:=fun c:BankConfig w=>∃ t,tick^[t] (initialCursor w k)=⟨op,c⟩
    let id:=(backgroundScript k σ op).tag;let η:=laneWords id v;let size:=ctl.baseSize;let initial:=initConfig w [k,size];let used:=ctl.age*slice;let svc:=ctl.quota cap;let bg:=ctl.roles.background
    DemandMatches (demand R cap slice k σ last w) ω v → 2 ≤ size →
    ∀c:BankConfig w,reach c → c.cpu.pc=loc .initSlice → c.cpu.input=[] → c.cpu.mem Reg.one=1 → c.cpu.mem Reg.zero=0 →
    c.cpu.mem Reg.initQuota=BitVec.ofNat w slice → c.cpu.mem Reg.service=BitVec.ofNat w svc → c.cpu.mem Reg.background=BitVec.ofNat w bg.val →
    max 6 (max slice svc) < 2^(w-1) → InitializerAt R k size slice ctl.age η bg id seen past c →
    ((∃z,complete R η initial=some z) ∨ ∃j,BankCompleted L (bankRun L ω c j)) →
    ∃ (n : ℕ) (finish : Bool) (t : ℕ), n ≤ t ∧ t ≤ (n+1)*(R.length+48) ∧ let d:=bankRun L ω c t
      d.cpu.pc=loc (if finish then .serve else .sweep) ∧ (finish=false → svc=0) ∧ d.cpu.mem Reg.initReady=(if finish then 1 else 0) ∧
      InitializerAt R k size slice (ctl.age+1) η bg id seen past d ∧
      (∀b≠bg.val,∀a,d.cells (b,a)=c.cells (b,a)) ∧ (∀ r,2 ≤ r → (r<16 ∨ 22 ≤ r) → r∉([24,103,104,105,106,107,108]:List ℕ) →
        (r<sourceMarks R bg ∨ sourceMarks R bg+R.length ≤ r) → d.cpu.mem r=c.cpu.mem r) ∧
      d.cpu.input=[] ∧ d.cpu.output=c.cpu.output ∧ (∀ j≠id,seen d.cpu.coinPos j=seen c.cpu.coinPos j) ∧ reach d ∧
      (∀ N,IsCompleted R (run R η initial N) → N ≤ History.first size*slice → n ≤ slice) ∧
      ∀j ≤ t,¬BankCompleted L (bankRun L ω c j) ∧
        ((bankRun L ω c j).cells.support.card ≤ c.cells.support.card ∨ ∃i ≤ n,
          ((bankRun L ω c j).cells.support.card:ℕ∞) ≤ (otherBankCells c bg.val:ℕ∞)+usedCells (run R η initial (used+i))+1) := by sorry

end DynApproxIdx.Main

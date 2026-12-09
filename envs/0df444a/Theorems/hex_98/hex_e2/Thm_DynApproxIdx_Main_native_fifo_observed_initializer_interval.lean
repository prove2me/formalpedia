-- Prove2me | Theorems.hex_98.hex_e2.Thm_DynApproxIdx_Main_native_fifo_observed_initializer_interval
-- name    : DynApproxIdx.Main.native_fifo_observed_initializer_interval
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T20:10:37.855062+00:00
-- url     : https://prove2.me/theorems/98e2f642-3314-55fe-bf1b-5f3a95169430
-- title:
--   An observed external return forces every attempted background initialization instruction to make progress
-- statement:
--   On an arbitrary matched tape the physical resumable initializer either exhausts its zero-service allowance or reaches its first blocked source instruction. It suffices that the resumed source initialization eventually completes or that the physical host eventually reaches a new external read. The result gives actual steps and source state, exact role-bank memories and lane counters, arrival at the proper next control block, and all-prefix time and space estimates. No unused virtual operation or unrelated tape must terminate.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Inversion of actual host progress for the interrupted background initializer, Appendix A.

import Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO

theorem native_fifo_observed_initializer_interval (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (scan : OracleScanSpec) (R : Program) (cap slice k : ℕ) (σ : List Op) (last op w : ℕ) (ω v : ℕ→BitVec w) :
    let L:=program R cap slice;let loc:=address R cap slice;let seen:=fun r=>(virtualLanes (oracle R cap slice k σ last w) (initialCursor w k) v r).seen
    let tick:=hostTick L (σ.map Op.words) last ω;let reach:=fun c:BankConfig w=>∃ t,tick^[t] (initialCursor w k)=⟨op,c⟩
    let id:=(backgroundScript k σ op).tag;let η:=laneWords id v
    DemandMatches (demand R cap slice k σ last w) ω v → ∀ (u : BankConfig w) (s : Config w) (q service : ℕ) (bg : Fin 3),reach u → u.cpu.pc=loc .initSlice →
    u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.input=[] → u.cpu.mem Reg.initReady=0 →
    u.cpu.mem Reg.initQuota=BitVec.ofNat w q → u.cpu.mem Reg.service=BitVec.ofNat w service → u.cpu.mem Reg.background=BitVec.ofNat w bg.val →
    max 6 (max q service)<2^(w-1) → InitDispatch.Saved u s.input → SourcePCMarks u (sourceMarks R bg) R.length s.pc →
    (∀ a,u.cells (bg.val,a)=s.mem a) → seen u.cpu.coinPos id=s.coinPos →
    ((∃ z,complete R η s=some z) ∨ ∃ j,BankCompleted L (bankRun L ω u j)) →
    ∃ (n : ℕ) (finish : Bool),let y:=run R η s n
      (∀ i<n,jobRunning R (run R η s i)) ∧ (n≤q ∨ 0<service) ∧
      (if finish then ¬(q≤n ∧ service=0) ∧ IsCompleted R y else n=q ∧ service=0) ∧
      ∃ t,n≤t ∧ t≤(n+1)*(R.length+48) ∧ let d:=bankRun L ω u t
        d.cpu.pc=loc (if finish then .serve else .sweep) ∧ (finish=false → InitDispatch.Saved d y.input) ∧
        d.cpu.mem Reg.initReady=(if finish then 1 else 0) ∧ SourcePCMarks d (sourceMarks R bg) R.length y.pc ∧
        (∀a,d.cells (bg.val,a)=y.mem a) ∧ (∀ b≠bg.val,∀ a,d.cells (b,a)=u.cells (b,a)) ∧
        (∀ r,2≤r → (r<16 ∨ 22≤r) → r∉([24,103,104,105,106,107,108]:List ℕ) → (r<sourceMarks R bg ∨ sourceMarks R bg+R.length≤r) → d.cpu.mem r=u.cpu.mem r) ∧
        d.cpu.input=[] ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos+(y.coinPos-s.coinPos) ∧
        seen d.cpu.coinPos id=y.coinPos ∧ (∀ b≠id,seen d.cpu.coinPos b=seen u.cpu.coinPos b) ∧ reach d ∧
        ∀j≤t,¬BankCompleted L (bankRun L ω u j) ∧ ∃ i≤n,((bankRun L ω u j).cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells (run R η s i)+1 := by sorry

end DynApproxIdx.Main

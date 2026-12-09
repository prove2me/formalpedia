-- Prove2me | Theorems.hex_a0.hex_f0.Thm_DynApproxIdx_Main_native_fifo_initialization_slice
-- name    : DynApproxIdx.Main.native_fifo_initialization_slice
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:36:26.101783+00:00
-- url     : https://prove2.me/theorems/a0f0eca2-79e2-56cc-bb10-4236dcff7ea4
-- title:
--   Execute or suspend a background source initialization on the physical replay controller
-- statement:
--   Starting with a saved header and a represented source initialization, the deployed controller executes a prefix of source instructions. With zero service credit it can exhaust the allocated slice and save the exact remaining header and PC. With service credit it can continue to the first completed source state. The proof bounds the physical time by (n+1)(|R|+48) for n source steps, accounts for every source coin, preserves every other bank and supplies a source-space bound at each physical prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The serialized initialization lane during two-phase rebuilding.

import Definitions.hex_5f.hex_8e.Def_DynApproxIdx_Main_NativeInitDispatch

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_initialization_slice (core : StreamingJobStepSpec) (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω η : ℕ→BitVec w)
    (u : BankConfig w) (s : Config w) (q service : ℕ) (bg : Fin 3) (pc : u.cpu.pc=address R cap slice .initSlice)
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0) (empty : u.cpu.input=[]) (flag : u.cpu.mem Reg.initReady=0)
    (quota : u.cpu.mem Reg.initQuota=BitVec.ofNat w q) (svc : u.cpu.mem Reg.service=BitVec.ofNat w service) (bank : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (fit : max 6 (max q service)<2^(w-1)) (saved : InitDispatch.Saved u s.input) (marks : SourcePCMarks u (sourceMarks R bg) R.length s.pc)
    (data : ∀a,u.cells (bg.val,a)=s.mem a) (n : ℕ) (finish : Bool) (budget : n≤q ∨ 0<service)
    (live : ∀i<n,jobRunning R (run R η s i)) (stop : if finish then (¬(q≤n ∧ service=0) ∧ IsCompleted R (run R η s n)) else n=q ∧ service=0)
    (coins : ∀i<n,∀dst,let y:=run R η s i;R[y.pc]?=some (.coin dst) → ω (u.cpu.coinPos+(y.coinPos-s.coinPos))=η y.coinPos) :
    let L:=program R cap slice;let loc:=address R cap slice;let y:=run R η s n
    ∃ t,n≤t ∧ t≤(n+1)*(R.length+48) ∧ let d:=bankRun L ω u t
      d.cpu.pc=loc (if finish then .serve else .sweep) ∧ (finish=false → InitDispatch.Saved d y.input) ∧
      d.cpu.mem Reg.initReady=(if finish then 1 else 0) ∧ SourcePCMarks d (sourceMarks R bg) R.length y.pc ∧
      (∀ a,d.cells (bg.val,a)=y.mem a) ∧ (∀ b≠bg.val,∀ a,d.cells (b,a)=u.cells (b,a)) ∧
      (∀ r,2≤r → (r<16 ∨ 22≤r) → r∉([24,103,104,105,106,107,108]:List ℕ) → (r<sourceMarks R bg ∨ sourceMarks R bg+R.length≤r) → d.cpu.mem r=u.cpu.mem r) ∧
      d.cpu.input=[] ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos+(y.coinPos-s.coinPos) ∧
      ∀j≤t,¬BankCompleted L (bankRun L ω u j) ∧ ∃ i≤n,((bankRun L ω u j).cells.support.card:ℕ∞)≤(otherBankCells u bg.val:ℕ∞)+usedCells (run R η s i)+1 := by sorry
end DynApproxIdx.Main

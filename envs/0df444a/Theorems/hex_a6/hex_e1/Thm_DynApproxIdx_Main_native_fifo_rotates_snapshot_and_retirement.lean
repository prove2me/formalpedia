-- Prove2me | Theorems.hex_a6.hex_e1.Thm_DynApproxIdx_Main_native_fifo_rotates_snapshot_and_retirement
-- name    : DynApproxIdx.Main.native_fifo_rotates_snapshot_and_retirement
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:57:37.205216+00:00
-- url     : https://prove2.me/theorems/a6e1944e-f3d2-52c4-b678-1fc169ac7a8b
-- title:
--   Native phase rotation restarts from the previous snapshot and measures its retired source
-- statement:
--   At a completed phase, the real supervisor exchanges both pairs of storage bases, turns the complete current edit log into the next immutable worker input, and starts the next reconstruction with a physically empty open log. All sparse storage outside the ten low worker words is unchanged. The new background source has zero cells, and the actual measured retired source has the indicated sweep budget. The inactive source banks, clock constants, unmodified registers, and both one-hot mark frames are exact, with the original instruction and prefix-space bounds.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Physical phase boundary of asynchronous native FIFO reconstruction.

import Definitions.hex_8c.hex_59.Def_DynApproxIdx_Main_NativeRotationArenas

namespace DynApproxIdx.Main
open DynBrooks NativeFIFO NativeFIFO.SnapshotArenas

theorem native_fifo_rotates_snapshot_and_retirement (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (swapped : Bool) (T : List ℕ) (edits : List Op) (s : ℕ) (bg ret : Fin 3) (wide:11 ≤ w) :
    let loc:=address R cap slice;let L:=program R cap slice;let a:=physical w swapped
    let n:=(edits.foldl (fun t o=>o.apply t) T).length;let q:=phaseLength s;let m:=(bankKeys u ret.val).card
    u.cpu.pc=loc .rotate → u.cpu.mem Reg.one=1 → u.cpu.mem Reg.zero=0 → u.cpu.mem Reg.two=2 → u.cpu.mem Reg.five=5 →
    u.cpu.mem Reg.seven=7 → u.cpu.mem Reg.workFactor=BitVec.ofNat w 131072 →
    u.cpu.mem Reg.scale=BitVec.ofNat w s → u.cpu.mem Reg.rounds=BitVec.ofNat w q → u.cpu.mem 3=BitVec.ofNat w n →
    u.cpu.mem Reg.background=BitVec.ofNat w bg.val → u.cpu.mem Reg.retired=BitVec.ofNat w ret.val →
    u.cpu.mem Reg.openCount=BitVec.ofNat w edits.length → Pointers a u.cpu.mem →
    n ≤ s → q<2^w → m<2^w → 2^Nat.clog 2 edits.length<2^(w-1) → 2^Nat.clog 2 s<2^(w-1) →
    Rebuilt a (workerView u 0) T → EditArray (workerView u 0) a.active a.size T.length edits → Confined a (workerView u 0) →
    (∀ i,u.cells (bg.val,i)=0) →
    ∃ t,t ≤ 400+R.length+5*(Nat.clog 2 edits.length+Nat.clog 2 s) ∧ let d:=bankRun L ω u t;
      d.cpu.pc=loc .waitInput ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      RotationState R a T edits s bg ret u d ∧ (∀ j ≤ t,(bankRun L ω u j).cells.support.card ≤ u.cells.support.card+10) ∧
      (∀ j<t,¬BankCompleted L (bankRun L ω u j)) ∧ (BankCompleted L d ↔ u.cpu.input=[]) := by sorry

end DynApproxIdx.Main

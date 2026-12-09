-- Prove2me | Theorems.hex_64.hex_b7.Thm_DynApproxIdx_Main_native_fifo_sweep_and_clock
-- name    : DynApproxIdx.Main.native_fifo_sweep_and_clock
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:35:14.459513+00:00
-- url     : https://prove2.me/theorems/64b7b482-7b94-5f0a-a3af-bfdb27260d00
-- title:
--   Execute physical retired-bank reclamation and advance the native replay clock
-- statement:
--   Let the round's scheduled work be the increment in cumulative reclamation. From the deployed supervisor's sweep entry, at most six instructions per reclaimed cell plus 33 instructions reach the next input boundary or the phase-rotation entry. The retired bank loses exactly the scheduled cells, every other bank remains intact, and no prefix increases sparse occupancy. The remaining service quota, role rotation and new scale agree with the abstract clock. The proof also gives the frame for every register outside the sweep and clock scratch registers.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Current-scale memory accounting and rotation of the three source banks in dynamic phase rebuilding.

import Definitions.hex_d6.hex_dc.Def_DynApproxIdx_Main_NativePhaseClockImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_sweep_and_clock (linked : LinkedProgramSpec) (rel : BankRegLinkSpec) (retire : RetirementBankSpec) (clk : PhaseClockSpec)
    (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w) (s : ReplayController) (k : ℕ) (o : Op)
    (m q r : ℕ) (pc : u.cpu.pc=address R cap slice .sweep) (header : NativeClockHeader u s)
    (sp : u.cpu.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota m q)) (zero : u.cpu.mem Reg.zero=0) (one : u.cpu.mem Reg.one=1)
    (rz : u.cpu.mem (Reg.retireBase+3)=0) (ro : u.cpu.mem (Reg.retireBase+4)=1) (cnt : (bankKeys u s.roles.retired.val).card=m-sweptSlots m q r)
    (min : u.cpu.mem Reg.minimum=BitVec.ofNat w (2^k)) (len : u.cpu.mem Reg.newLength=BitVec.ofNat w (TextScan.nextLength s.textLength o))
    (co : u.cpu.mem (Reg.clockBase+4)=1) (cz : u.cpu.mem (Reg.clockBase+5)=0) (capacity : u.cpu.mem (Reg.clockBase+6)=BitVec.ofNat w cap)
    (seven : u.cpu.mem (Reg.clockBase+13)=BitVec.ofNat w 7) (eight : u.cpu.mem (Reg.clockBase+14)=BitVec.ofNat w 8)
    (mf : m+1<2^(w-1)) (age : 2*(s.age+1)+8<2^(w-1)) (size : s.baseSize+8<2^(w-1)) (nextSize : max (TextScan.nextLength s.textLength o) (2^k)+8<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice;let work:=sweptSlots m q (r+1)-sweptSlots m q r
    ∃ t≤6*work+33,let d:=bankRun L ω u t
      d.cpu.pc=(if s.switches then loc .rotate else loc .waitInput) ∧ NativeClockHeader d (s.advance k cap o) ∧
      d.cpu.mem (Reg.clockBase+8)=BitVec.ofNat w (s.quota cap) ∧ (bankKeys d s.roles.retired.val).card=m-sweptSlots m q (r+1) ∧
      d.cells.support.card+work=u.cells.support.card ∧ (∀ b≠s.roles.retired.val,∀ a,d.cells (b,a)=u.cells (b,a)) ∧
      (∀ a,a∉([24,32,33,39,40,41,42,43,44,47,48,49,50]:List ℕ) → d.cpu.mem a=u.cpu.mem a) ∧
      d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧ ∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card := by sorry
end DynApproxIdx.Main

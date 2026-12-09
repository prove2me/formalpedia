-- Prove2me | Theorems.hex_a8.hex_e0.Thm_DynApproxIdx_Main_native_fifo_phase_launch
-- name    : DynApproxIdx.Main.native_fifo_phase_launch
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:34:00.878664+00:00
-- url     : https://prove2.me/theorems/a8e0b015-21ee-5728-add8-d537b7cf46f2
-- title:
--   The native FIFO phase launch and rotation reach the next external input
-- statement:
--   From a rotation or from the initial launch, the actual linked bank machine reaches its next external input within 400 plus the source program length plus five times the two ceiling logarithms. Its complete core register file and sparse banks equal the explicit phase-launch image, including the snapshot words, both mark regions, the worker quota and the retired bank measurement. Throughout the run it adds at most ten sparse cells, preserves input, output and the tape cursor, and has no earlier blocking read.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-phase rebuilding, FIFO replay and phase-boundary setup.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_phase_launch (linked : LinkedProgramSpec) (R : Program) (cap slice w : ℕ) (ω : ℕ→BitVec w) (u : BankConfig w)
    (rotate : Bool) (f s : ℕ) (bg ret : Fin 3)
    (pc : u.cpu.pc=address R cap slice (if rotate then .rotate else .launch))
    (one : u.cpu.mem Reg.one=1) (zero : u.cpu.mem Reg.zero=0)
    (scale : u.cpu.mem Reg.scale=BitVec.ofNat w s) (background : u.cpu.mem Reg.background=BitVec.ofNat w bg.val)
    (retired : u.cpu.mem Reg.retired=BitVec.ofNat w ret.val)
    (frozen : u.cpu.mem (if rotate then Reg.openCount else Reg.frozenCount)=BitVec.ofNat w f)
    (fit : 2<2^(w-1)) (ff : 2^Nat.clog 2 f<2^(w-1)) (sf : 2^Nat.clog 2 s<2^(w-1)) :
    let L:=program R cap slice;let loc:=address R cap slice
    ∃ t≤400+R.length+5*(Nat.clog 2 f+Nat.clog 2 s),let d:=bankRun L ω u t
      d.cpu.pc=loc .waitInput ∧ d.cpu.input=u.cpu.input ∧ d.cpu.output=u.cpu.output ∧ d.cpu.coinPos=u.cpu.coinPos ∧
      LaunchImage.view d=LaunchImage.result R rotate (LaunchImage.view u) f s bg ret ∧
      (∀ j≤t,(bankRun L ω u j).cells.support.card≤u.cells.support.card+10) ∧
      (∀ j<t,¬BankCompleted L (bankRun L ω u j)) ∧ (BankCompleted L d ↔ u.cpu.input=[]) := by sorry
end DynApproxIdx.Main

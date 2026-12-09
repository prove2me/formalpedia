-- Prove2me | Theorems.hex_5c.hex_6c.Thm_DynApproxIdx_Main_native_fifo_phase_launch_values
-- name    : DynApproxIdx.Main.native_fifo_phase_launch_values
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:34:09.577479+00:00
-- url     : https://prove2.me/theorems/5c6c9860-d8a6-54b5-9710-3f2f92f50120
-- title:
--   Recover every source and worker launch header from the physical phase image
-- statement:
--   The launched worker receives exactly the ten prescribed sparse words, while every other sparse address retains its original contents. The native source and snapshot PC files are one-hot at instruction zero and all other source marks survive. The frozen source header has the original threshold and the new scale, the snapshot script has exactly twice the scale minus the text length slots, and the worker and sweep quotas are the closed natural-number formulas used by the replay schedule.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Phase-local worker initialization, active-source marks, and retirement quotas.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_phase_launch_values (R : Program) (w : ℕ) (u : LaunchImage.Image w) (rotate : Bool) (f s n q : ℕ) (bg ret : Fin 3) :
    let a:=if rotate then LaunchImage.execute u LaunchImage.rotateOps else u
    a.mem Reg.one=1 → a.mem Reg.zero=0 → a.mem Reg.two=2 → a.mem Reg.five=5 → a.mem Reg.seven=7 →
    a.mem Reg.workFactor=BitVec.ofNat w 131072 → a.mem Reg.rounds=BitVec.ofNat w q →
    a.mem Reg.frozenCount=BitVec.ofNat w f → a.mem Reg.scale=BitVec.ofNat w s → a.mem 3=BitVec.ofNat w n →
    n ≤ s → q<2^w → a.bankCount ret.val<2^w →
    let b:=LaunchImage.result R rotate u f s bg ret;let m:=2^Nat.clog 2 f
    let rows : List (ℕ×BitVec w):=[(20,7),(21,BitVec.ofNat w (7*m)),(22,a.mem Reg.frozenLog),(23,a.mem Reg.treeScratch),
      (25,a.mem Reg.oldText),(26,a.mem Reg.nextText),(27,a.mem Reg.frozenLog+BitVec.ofNat w (7*f)),(28,BitVec.ofNat w (m-f)),(29,BitVec.ofNat w n),(30,5)]
    b.mem Reg.workQuota=BitVec.ofNat w (131072*(1+Nat.clog 2 s)) ∧ b.mem Reg.sweepQuota=BitVec.ofNat w (sweepQuota (a.bankCount ret.val) q) ∧
    b.mem Reg.baseLength=BitVec.ofNat w n ∧ b.mem Reg.snapCursor=0 ∧ b.mem Reg.snapLimit=BitVec.ofNat w (2*s-n) ∧
    b.mem Reg.head=0 ∧ b.mem Reg.tail=0 ∧ b.mem Reg.workReady=0 ∧ b.mem Reg.initReady=0 ∧ b.mem Reg.rawLeft=0 ∧
    b.mem Reg.bgTag=a.mem Reg.k ∧ b.mem Reg.bgPos=BitVec.ofNat w s ∧ b.mem Reg.bgLetter=0 ∧ b.mem Reg.bgPending=2 ∧
    (∀ i<seededSnapshot.length,b.mem (workerMarks R+i)=if i=0 then 0-1 else 0) ∧
    (∀ i<R.length,b.mem (sourceMarks R bg+i)=if i=0 then 0-1 else 0) ∧
    (∀ r≥128,¬(workerMarks R≤r ∧ r<workerMarks R+seededSnapshot.length) → ¬(sourceMarks R bg≤r ∧ r<sourceMarks R bg+R.length) → b.mem r=a.mem r) ∧
    ∀ j v,b.cells (j,v)=if j=snapshotBank then (rows.reverse.lookup v).getD (a.cells (j,v)) else a.cells (j,v) := by sorry
end DynApproxIdx.Main

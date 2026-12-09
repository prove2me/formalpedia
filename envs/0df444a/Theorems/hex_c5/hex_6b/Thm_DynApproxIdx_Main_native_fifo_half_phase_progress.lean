-- Prove2me | Theorems.hex_c5.hex_6b.Thm_DynApproxIdx_Main_native_fifo_half_phase_progress
-- name    : DynApproxIdx.Main.native_fifo_half_phase_progress
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T19:37:07.731865+00:00
-- url     : https://prove2.me/theorems/c56b8e90-7b1f-5985-a23a-0f864dce6ffd
-- title:
--   The two preemptible initializers meet the first positive replay quota
-- statement:
--   In each replay round, both the frozen worker and the background source spend the lesser of their remaining instructions and the round budget until the first positive service credit. At that credit they finish all remaining work. The exact completed flag includes the case in which a zero-credit round stops on the last instruction before detecting the blocked read. Any task within the half-phase deadline spends at most one round budget even at the first positive credit. The source startup bound K times the scale implies this deadline for the actual initial source configuration, with every earlier instruction still running.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Incremental initialization during the first half of a replay phase.

import Definitions.hex_8a.hex_34.Def_DynApproxIdx_Main_PhaseSlicing

namespace DynApproxIdx.Main
open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeFIFO

theorem native_fifo_half_phase_progress (cap : ℕ) (flush : Flushes cap) (ctl : ReplayController) (scale : 2≤ctl.baseSize) :
    let first:=(phaseLength ctl.baseSize+1)/2;let svc:=ctl.quota cap
    (0<first ∧ 0<cap ∧ (0<svc ↔ first≤ctl.age+1)) ∧
    (∀ q N,let n:=PhaseSlicing.remaining first q N ctl.age;let flag:=PhaseSlicing.ready first q N ctl.age
      let executed:=if flag then 0 else if svc=0 then min n q else n
      let done:=flag || decide (n<q ∨ svc≠0)
      executed+PhaseSlicing.remaining first q N (ctl.age+1)=n ∧ done=PhaseSlicing.ready first q N (ctl.age+1) ∧
      (flag=true → n=0) ∧ (flag=false → (executed≤q ∨ 0<svc) ∧ (if done then ¬(q≤executed ∧ svc=0) ∧ executed=n else executed=q ∧ svc=0)) ∧
      (N≤first*q → executed≤q)) ∧
    (∀ (R : Program) (K : ℝ) (k w : ℕ) (η : ℕ→BitVec w) (τ : List Op) (V : ℝ),
      SourceJobTimes R η k ctl.baseSize τ (K*ctl.baseSize) V →
      let q:=initialSteps K;let s:=initConfig w [k,ctl.baseSize]
      ∃ N,N≤first*q ∧ IsCompleted R (run R η s N) ∧ ∀ r,
        let n:=PhaseSlicing.remaining first q N r;let p:=run R η s (N-n)
        IsCompleted R (run R η p n) ∧ (∀i<n,jobRunning R (run R η p i)) ∧
          (first≤r → n=0 ∧ PhaseSlicing.ready first q N r=true)) := by sorry
end DynApproxIdx.Main

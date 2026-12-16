-- Prove2me | Theorems.hex_8a.hex_1a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_dense_start_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_dense_start_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T00:28:22.862628+00:00
-- url     : https://prove2.me/theorems/8a1a73c1-f2ec-59c8-bdaf-2b940bf80d3a
-- title:
--   The dense scheduler starts with the required parameters and empty memory
-- statement:
--   For dense inputs, the dispatcher reaches the parameter code after six instructions. The parameter code reaches the scheduler continuation with both accuracy values and the capacity bits set.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private moveOnlineProgram exactDispatchPrefix schedulerParameterPrelude schedulerCapacityPrefix from Definitions.hex_19.hex_31.Def_AdaptiveRefresh_Main_Reduction_SchedulerDenseStart

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_dense_start_specifications :
  (∀ (dense : OnlineProgram) {n m T : ℕ}
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m),
    let q := interaction (unweightedSchedulerProgram dense) n m 0 T ε G false S ω 6
    q.machine.pc = 95 ∧ q.work = 6 ∧ q.done = false ∧ q.machine.halted = false ∧
      q.G = G ∧ q.outputs = [] ∧ q.machine.nm = (fun _ => 0) ∧ q.machine.rm = (fun _ => 0) ∧
      q.machine.nr 32 = n ∧ q.machine.nr 25 = m) ∧
  (∀ (dense : OnlineProgram) {n m T : ℕ}
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m) (j : ℕ) (high : 63 ≤ j),
    let q := interaction (unweightedSchedulerProgram dense) n m 0 T ε G false S ω 6
    q.machine.nr j = 0 ∧ q.machine.rr j = 0 ∧ q.history = ([],[],[])) ∧
  (∀ (dense : OnlineProgram) (pc : ℕ),
    (unweightedSchedulerProgram dense)[95 + pc]? = (moveOnlineProgram 95 dense)[pc]?) ∧
  (∀ (C K : ℕ) (continuation : OnlineProgram)
    {n m T : ℕ} {ε : ℝ} (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (hpc : s.machine.pc = 0) (hh : s.machine.halted = false)
    (hd : s.done = false) (hM : s.machine.nr 25 = m) (hm : 2 ≤ m),
    let steps := 5 * capacityBits m + 22
    let t := (onlineStep (schedulerParameterProgram C K continuation)
      n m 0 T ε G false S ω)^[steps] s
    t.machine.pc = 26 ∧ t.work = s.work + steps ∧ t.done = false ∧ t.machine.halted = false ∧
      t.machine.rr 6 = schedulerConductance K m ∧
      t.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.G = s.G ∧ t.outputs = s.outputs ∧ t.history = s.history ∧ t.machine.nr 2 = capacityBits m ∧
      t.machine.rr 2 = (capacityBits m : ℝ) ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, 63 ≤ j → t.machine.nr j = s.machine.nr j ∧ t.machine.rr j = s.machine.rr j)) ∧
  (∀ (C K : ℕ) (continuation : OnlineProgram)
    {n m T : ℕ} (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (hn : 0 < n) (hm : n < m),
    let t := interaction (unweightedSchedulerProgram (schedulerParameterProgram C K continuation))
      n m 0 T ε G false S ω (5 * capacityBits m + 28)
    t.machine.pc = 121 ∧ t.work = 5 * capacityBits m + 28 ∧
      t.done = false ∧ t.machine.halted = false ∧
      t.machine.rr 6 = schedulerConductance K m ∧
      t.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.G = G ∧ t.outputs = [] ∧ t.machine.nr 2 = capacityBits m ∧
      t.machine.rr 2 = (capacityBits m : ℝ) ∧
      t.machine.nm = (fun _ => 0) ∧ t.machine.rm = (fun _ => 0) ∧
      t.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → t.machine.nr j = 0 ∧ t.machine.rr j = 0)) := by sorry

end AdaptiveRefresh.Main.Reduction

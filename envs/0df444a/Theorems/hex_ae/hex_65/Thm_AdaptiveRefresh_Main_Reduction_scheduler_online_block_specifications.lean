-- Prove2me | Theorems.hex_ae.hex_65.Thm_AdaptiveRefresh_Main_Reduction_scheduler_online_block_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_online_block_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T08:07:31.745181+00:00
-- url     : https://prove2.me/theorems/ae65d316-af58-573e-919c-22f46bed744a
-- title:
--   Link arithmetic handlers to online scheduler execution
-- statement:
--   A padded arithmetic trace agrees with the corresponding live online block. The linked handlers dispatch edits and reset the write log while preserving the required state.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_1f.hex_6f.Def_AdaptiveRefresh_Main_Reduction_SchedulerEditDispatch
import Definitions.hex_ea.hex_82.Def_AdaptiveRefresh_Main_Reduction_SchedulerActivationLaw
import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_online_block_specifications :
  (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false),
    let q := (arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks] s.machine
    (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[ticks] s =
      {s with machine := q, work := s.work + ticks}) ∧
  (∀ (leading trailing : OnlineProgram)
    (block : List ArithmeticInstruction) (n m T : ℕ) (ε : ℝ) (G : Graph)
    (S : Strategy) (ω : BucketTape) (s : InteractionState) (ticks : ℕ)
    (running : s.done = false)
    (live : ((arithmeticStep (List.replicate leading.length .halt ++ block))^[ticks]
      s.machine).halted = false) (i : ℕ) (hi : i < ticks),
    let t := (onlineStep (leading ++ block.map .core ++ trailing) n m 0 T ε G false S ω)^[i] s
    leading.length ≤ t.machine.pc ∧ t.machine.pc < leading.length+block.length) ∧
  (∀ (pre post : OnlineProgram) (finish remove erase birth n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (empty : s.machine.nr 60 = 0),
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let machine := {s.machine with pc := finish, nr := Function.update s.machine.nr 8 0}
    (onlineStep (pre ++ code.map OnlineInstruction.core ++ post) n m 0 T ε G false S ω)^[2] s =
      {s with machine := machine, work := s.work+2}) ∧
  (∀ (pre post : OnlineProgram) (finish remove erase birth pc i n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (more : 0 < s.machine.nr 60) (cursor : s.machine.nr 28 = physicalChildCell s.machine (3*i+1))
    (step : s.machine.nr 12 = 2*2^s.machine.nr 2) {e : Edge}
    (row : (readOutput (activeChildState s.machine pc))[i]? = some e) (tag : e.id ≤ 2)
    (hasBirth : e.id = 2 → ∃ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims),
    let code := schedulerEditDispatchCode pre.length finish remove erase birth
    let P := pre ++ code.map OnlineInstruction.core ++ post
    let ticks := 2 + (if e.id = 2 then 14 else 8) + (if e.id = 0 then 4 else if e.id = 1 then 6 else 10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine, work := s.work+ticks} ∧
    t.machine.pc = (if e.id = 0 then remove else if e.id = 1 then erase else birth) ∧
    t.machine.halted = false ∧ t.machine.nr 27 = e.u ∧ t.machine.nr 15 = e.v ∧
    t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (e.id < 2 → t.machine.nr 60 = s.machine.nr 60-1 ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+1)+1)) ∧
    (∀ dims, (readOutput (activeChildState s.machine pc))[i+1]? = some dims → e.id = 2 →
      t.machine.nr 10 = dims.id ∧ t.machine.nr 11 = dims.u ∧
      t.machine.nr 60 = s.machine.nr 60-2-dims.id-dims.u ∧ t.machine.nr 28 = physicalChildCell s.machine (3*(i+2)+1)) ∧
    (∀ j, j ∉ ([8,10,11,13,15,27,28,60] : List ℕ) → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (jump n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ resetStoreLogCode.map .core ++ [.core (.jump jump)] ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false),
    (onlineStep P n m 0 T ε G false S ω)^[3] s =
      {s with
        machine := {s.machine with
          pc := jump
          nr := Function.update (Function.update s.machine.nr 8 0) 40 (s.machine.nr 38)}
        work := s.work+3}) ∧
  (∀ (setup next tail : List ArithmeticInstruction)
    (s : ArithmeticState) (setupTicks nextTicks : ℕ)
    (live : ((arithmeticStep setup)^[setupTicks] s).halted = false)
    (reaches : ((arithmeticStep setup)^[setupTicks] s).pc = setup.length)
    (nextLive : ((arithmeticStep next)^[nextTicks] {(arithmeticStep setup)^[setupTicks] s with pc := 0}).halted = false),
    let afterSetup := (arithmeticStep setup)^[setupTicks] s
    let u := {afterSetup with pc := 0}
    let code := setup ++ next.map (relocateBranch setup.length) ++ tail
    (arithmeticStep code)^[nextTicks+setupTicks] s = shiftPC setup.length ((arithmeticStep next)^[nextTicks] u)) := by sorry

end AdaptiveRefresh.Main.Reduction

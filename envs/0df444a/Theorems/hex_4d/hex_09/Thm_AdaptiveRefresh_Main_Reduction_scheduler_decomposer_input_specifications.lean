-- Prove2me | Theorems.hex_4d.hex_09.Thm_AdaptiveRefresh_Main_Reduction_scheduler_decomposer_input_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_decomposer_input_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T00:00:16.45912+00:00
-- url     : https://prove2.me/theorems/4d0936ee-e0e3-598b-9ab0-108fcaf6c533
-- title:
--   Correctness of the decomposer's input setup and update guard
-- statement:
--   The setup constructs the encoded unweighted input in the reserved buffers. The guard allows unit-weight insertions and deletions and stops at a non-unit insertion.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private decomposerDimensions writeUnitWeights from Definitions.hex_dd.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDecomposerInputs

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_decomposer_input_specifications :
  (∀ (pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = pre.length) (hl : s.machine.halted = false) (hd : s.done = false)
    (id u v : ℕ) (w : ℝ) (msg : s.message = ([0,id,u,v],[w])) (nonunit : w ≠ 1),
    let P := pre ++ unweightedUpdateGuard pre.length continuation ++ post
    let ticks := if w ≤ 1 then 8 else 7
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t.machine.halted = true ∧ t.outputs = s.outputs ∧ t.G = s.G ∧ t.history.2.2 = s.history.2.2) ∧
  (∀ (P pre post : OnlineProgram) (continuation n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (layout : P = pre ++ unweightedUpdateGuard pre.length continuation ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (add : Bool) (id u v : ℕ) (message : s.message = (if add then ([0,id,u,v],[1]) else ([1,id],[]))),
    let ticks := if add then 7 else 3
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = continuation ∧
    t.machine.halted = false ∧ t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
    (∀ j, j ≠ 8 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, j ≠ 13 → j ≠ 14 → t.machine.rr j = s.machine.rr j)) ∧
  (∀ (pre post : OnlineProgram) (update : Bool)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (s : InteractionState) (count : ℕ) (hp : s.machine.pc = pre.length)
    (hl : s.machine.halted = false) (hd : s.done = false)
    (remaining : s.machine.nr 11 = count) (zero : s.machine.nr 8 = 0) (one : s.machine.nr 9 = 1),
    let P := pre ++ copyDecomposerNatCode pre.length update ++ post
    let t := (onlineStep P n m b T ε G dec S ω)^[7*count+1] s
    let source := if update then s.message.1 else initialNatInput n m G
    let start := s.machine.nr 10
    let dst := s.machine.nr 12
    t = {s with machine := t.machine, work := s.work+7*count+1} ∧
      t.machine.pc = pre.length+7 ∧ t.machine.halted = false ∧ t.machine.rm = s.machine.rm ∧
      t.machine.rr = s.machine.rr ∧
      (∀ j, j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → t.machine.nr j = s.machine.nr j) ∧
      ∀ i, t.machine.nm i =
        if dst ≤ i ∧ i < dst+count then source[start+(i-dst)]?.getD 0 else s.machine.nm i) ∧
  (∀ {base edges : ℕ} {s t : ArithmeticState}
    (layout : DecomposerInputLayout base edges s)
    (registers : ∀ j, 17 ≤ j → j ≤ 22 → t.nr j = s.nr j),
    DecomposerInputLayout base edges t) ∧
  (∀ (pre post : OnlineProgram) (n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (openRun : s.done = false)
    (unit : UnweightedInput G) (space : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56),
    let P := pre ++ decomposerInputSetup pre.length ++ post
    let ticks := 37+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
    t.machine.pc = pre.length+(decomposerInputSetup pre.length).length ∧
    ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
    (∀ j, j = 1 ∨ j = 2 ∨ 25 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
    (∀ j, 15 ≤ j → t.machine.rr j = s.machine.rr j) ∧
    (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
    (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
    (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (s.machine.nr 57) = s.machine.rr 7)) := by sorry

end AdaptiveRefresh.Main.Reduction

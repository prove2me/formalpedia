-- Prove2me | Theorems.hex_6b.hex_ab.Thm_AdaptiveRefresh_Main_Reduction_scheduler_start_layout_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_start_layout_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T01:46:16.932372+00:00
-- url     : https://prove2.me/theorems/6babd2e7-8893-5551-8ed0-ed0721eec55c
-- title:
--   The dense entry links the arena, boot code, and continuation
-- statement:
--   The initialized prefix relocates a continuation with valid targets. The boot block sets the log and sampling strength, copies the decomposer input, and enters the child with the stated work bound. The assembled dense prefix reaches the first activation from an empty machine.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_cb.hex_bd.Def_AdaptiveRefresh_Main_Reduction_SchedulerStartLayout

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_start_layout_specifications :
  (∀ (C K d : ℕ) (continuation : OnlineProgram),
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) =
      schedulerInitializedPrefix C K d ++ continuation.map
        (relocateOnline (schedulerInitializedPrefix C K d).length)) ∧
  (∀ (C K d : ℕ) (suffix : OnlineProgram)
    (targets : ∀ op ∈ suffix, SchedulerTargetsAtLeast (schedulerInitializedPrefix C K d).length op),
    let front := schedulerInitializedPrefix C K d
    let continuation := suffix.map (relativeSchedulerInstruction front.length)
    unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = front ++ suffix) ∧
  (∀ (base K entry : ℕ),
    (schedulerBootCode base K entry).length = 80) ∧
  (∀ (base K entry : ℕ) (safe : base ≤ entry),
    ∀ op ∈ schedulerBootCode base K entry, SchedulerTargetsAtLeast base op) ∧
  (∀ (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1),
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 4+(2*(4*s.machine.nr 2+6)+10)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧
      t.machine.pc = pre.length+32 ∧ ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      t.machine.nm = s.machine.nm ∧ t.machine.rm = s.machine.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, j ≤ 59 ∨ 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0) ∧
  (∀ (pre post : OnlineProgram) (samplingK entry bits n m T : ℕ)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (hBits : s.machine.rr 2 = (bits : ℝ)) (active : 0 < s.machine.nr 1) (unit : UnweightedInput G)
    (room : s.machine.nr 58+childInputCells n G.length ≤ s.machine.nr 56),
    let P := pre ++ schedulerBootCode pre.length samplingK entry ++ post
    let ticks := 64+8*s.machine.nr 2+26*G.length
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.halted = false ∧ t.machine.pc = entry ∧
      ChildInputArrays t.machine n m (s.machine.rr 6) G ([],[]) ∧
      ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
      t.machine.nr 58 = s.machine.nr 58+childInputCells n G.length ∧
      t.machine.rr 62 = (10000*(samplingK*bits^2) : ℕ) ∧ t.machine.rr 63 = 0 ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 42 ≤ j ∧ j ≠ 58 → t.machine.nr j = s.machine.nr j) ∧
      (∀ j, 64 ≤ j → t.machine.rr j = s.machine.rr j) ∧
      (∀ i, i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i → t.machine.nm i = s.machine.nm i) ∧
      (∀ i, (i < s.machine.nr 58 ∨ t.machine.nr 58 ≤ i) → i ≠ s.machine.nr 57 →
        t.machine.rm i = s.machine.rm i) ∧ DecomposerInputLayout (s.machine.nr 58) G.length t.machine ∧
      (s.machine.nr 57 < s.machine.nr 58 → t.machine.rm (t.machine.nr 57) = s.machine.rr 7) ∧
      t.machine.nr 38 = ledgerLogAddress (t.machine.nr 2) (t.machine.nr 56) 0) ∧
  (∀ (C K d : ℕ) (continuation : OnlineProgram)
    (n m T : ℕ) (ε : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ) (hn : 0 < n) (hm : n < m),
    let arena := schedulerArenaCode d
    let code := embedCoreBlock [] arena (continuation.map (relocateOnline arena.length))
    let P := unweightedSchedulerProgram (schedulerParameterProgram C K code)
    let b := capacityBits m
    let bits := (d+1)*b
    let time := 5*b+28+(d+4+(4*bits+6)+8)
    let s := interaction P n m 0 T ε G false S ω time
    s.machine.pc = 121+arena.length ∧ s.work = time ∧ s.done = false ∧ s.machine.halted = false ∧
      s.machine.nr 1 = 1 ∧ s.machine.nr 2 = bits ∧ s.machine.nr 59 = 2 ∧
      s.machine.nr 57 = 8*2^bits ∧ s.machine.nr 58 = 18*2^bits ∧ s.machine.nr 56 = 32*2^bits ∧
      s.machine.rr 6 = schedulerConductance K m ∧ s.machine.rr 7 = schedulerAccuracy C (schedulerConductance K m) ε ∧
      s.machine.rr 2 = (b : ℝ) ∧
      s.G = G ∧ s.outputs = [] ∧ s.machine.nm = (fun _ => 0) ∧ s.machine.rm = (fun _ => 0) ∧
      s.history = ([],[],[]) ∧ (∀ j, 63 ≤ j → s.machine.nr j = 0 ∧ s.machine.rr j = 0)) ∧
  (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (pieceContextAddress s key) = 0) ∧
  (∀ {s : ArithmeticState} (empty : SchedulerEmptyLedger s) (key : ℕ),
    s.nm (frameRemovalAddress (s.nr 2) (s.nr 56) key) = 0) ∧
  (∀ (C K samplingK d n m T : ℕ)
    (P continuation : OnlineProgram)
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape)
    (hn : 0 < n) (dense : n < m) (capacity : G.length ≤ m) (unit : UnweightedInput G)
    (linked : unweightedSchedulerProgram (denseSchedulerWithArena C K d continuation) = P)
    («prefix» :
      let front := schedulerInitializedPrefix C K d
      let entry := front.length+(schedulerBootCode 0 samplingK 0).length
      (front++schedulerBootCode front.length samplingK entry) <+: P),
    let b := capacityBits m
    let bits := (d+1)*b
    let front := schedulerInitializedPrefix C K d
    let entry := front.length+(schedulerBootCode 0 samplingK 0).length
    let time := (5*b+28+(d+4+(4*bits+6)+8))+(64+8*bits+26*G.length)
    let t := interaction P n m 0 T ε G false S ω time
    t.machine.pc = entry ∧ t.done = false ∧ t.G = G ∧ t.outputs = [] ∧ t.work = time ∧
      t.history = ([],[],[]) ∧
      t.machine.nr 1 = 1 ∧ t.machine.nr 2 = bits ∧ t.machine.nr 1 < 2^t.machine.nr 2 ∧
      activeChildState t.machine 0 = ({} : ArithmeticState) ∧
      ChildInputArrays t.machine n m (schedulerConductance K m) G ([],[]) ∧ ChildLogConfigured t.machine ∧
      t.machine.nr 56 = 32*2^bits ∧ t.machine.nr 57 = 8*2^bits ∧ SchedulerEmptyLedger t.machine ∧
      DecomposerInputLayout (18*2^bits) G.length t.machine ∧
      t.machine.nr 58 = 18*2^bits+childInputCells n G.length ∧ t.machine.nr 63 = 0 ∧
      t.machine.rm (t.machine.nr 57) = schedulerAccuracy C (schedulerConductance K m) ε ∧
      t.machine.halted = false ∧
      t.machine.nr 38 = ledgerLogAddress bits (32*2^bits) 0 ∧
      t.machine.rr 62 = (10000*(samplingK*b^2) : ℕ)) := by sorry

end AdaptiveRefresh.Main.Reduction

-- Prove2me | Theorems.hex_ba.hex_95.Thm_AdaptiveRefresh_Main_Reduction_scheduler_birth_launch_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_birth_launch_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T09:50:14.111031+00:00
-- url     : https://prove2.me/theorems/ba95d296-dbcd-5993-9114-f640e3361eff
-- title:
--   A surviving birth enters its sampler with the correct input buffers and random calibration
-- statement:
--   Compose input loading, slot installation and the launch handler. The sampler starts in its new context with the prescribed coefficient, empty write log, and valid private memory.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_1e.hex_88.Def_AdaptiveRefresh_Main_Reduction_SchedulerBirthInput

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

theorem scheduler_birth_launch_specifications :
  (∀ (P pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ birthMountCode pre.length entry regs ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (fresh : StoredChild regs s.machine ({} : ArithmeticState))
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (active : 0 < s.machine.nr 1) (fits : s.machine.nr 1 < 2^s.machine.nr 2)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    {cn cm : ℕ} {η : ℝ} {birth : Graph} (input : ChildInputArrays s.machine cn cm η birth ([],[])),
    let ticks := (regs.length+1)*(4*s.machine.nr 2+11)+4
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 (s.machine.rr 62)} ∧
    ChildInputArrays t.machine cn cm η birth ([],[]) ∧ ChildLogConfigured t.machine ∧
    t.machine.nr 40 = t.machine.nr 38 ∧ t.machine.nr 1 = s.machine.nr 1 ∧
    t.machine.nr 2 = s.machine.nr 2 ∧ t.machine.nr 59 = s.machine.nr 59 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nm = s.machine.nm ∧
    t.machine.rm = Function.update s.machine.rm (slotAddressOfRegister s.machine 2000) (s.machine.rr 62) ∧
    (∀ j, j ∈ ([19,28,38,41,56,57,58,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    (∀ j, 17 ≤ j → j ≤ 24 → t.machine.nr j = s.machine.nr j)) ∧
  (∀ (P pre post : OnlineProgram) (n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState)
    (layout : P = pre ++ (birthInstallCode pre.length).map .core ++ post)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (stride : s.machine.nr 41 = 8*2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0))
    {cn cm : ℕ} {η : ℝ} {birth : Graph} (input : ChildInputArrays s.machine cn cm η birth ([],[])),
    let ticks := 12*s.machine.nr 2+45
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧
    t.machine.pc = pre.length+(birthInstallCode pre.length).length ∧ t.machine.halted = false ∧
    t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 59 = s.machine.nr 59+1 ∧
    StoredChild regs t.machine ({} : ArithmeticState) ∧ RegistersSupported regs (activeChildState t.machine 0) ∧
    ChildInputArrays t.machine cn cm η birth ([],[]) ∧ t.machine.rr = s.machine.rr ∧
    (∀ j, j = 2 ∨ 8 < j → j ∉ ([9,26,27,45,46,59] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    let slot := s.machine.nr 59
    let head := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) slot 0 0
    let d := s.machine.nr 41
    t.machine.nm = Function.update (Function.update (Function.update s.machine.nm
      (pieceContextAddress s.machine (s.machine.nr 27)) slot) (head+d) head) (head+d+d) head ∧
    t.machine.rm = s.machine.rm) ∧
  (∀ (pre post : OnlineProgram) (entry n m T : ℕ) (regs : List (Bool × ℕ))
    (ε : ℝ) (G : Graph) (S : Strategy) (ω : BucketTape) (s : InteractionState) (parents : List ℕ) (piece : Graph)
    (pc : s.machine.pc = pre.length) (live : s.machine.halted = false) (running : s.done = false)
    (payload : SchedulerBirthPayload s.machine parents piece)
    (positive : 0 < s.machine.nr 59) (fits : s.machine.nr 59 < 2^s.machine.nr 2)
    (freshNat : contextBankView s.machine.nm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (freshReal : contextBankView s.machine.rm (s.machine.nr 56) (s.machine.nr 2) (s.machine.nr 59) = fun _ => 0)
    (supported : RegistersSupported regs (activeChildState s.machine 0)) (used : (true,2000) ∈ regs)
    (logBase : s.machine.nr 38 = ledgerLogAddress (s.machine.nr 2) (s.machine.nr 56) 0)
    (logStride : s.machine.nr 41 = 8*2^s.machine.nr 2),
    let P := pre ++ schedulerBirthLaunchCode pre.length entry regs ++ post
    let inputTicks := 7*s.machine.nr 10+26*s.machine.nr 11+43
    let installTicks := 12*s.machine.nr 2+45
    let mountTicks := (regs.length+1)*(4*s.machine.nr 2+11)+4
    let ticks := mountTicks+(installTicks+inputTicks)
    let t := (onlineStep P n m 0 T ε G false S ω)^[ticks] s
    t = {s with machine := t.machine,work := s.work+ticks} ∧ t.machine.pc = entry ∧ t.machine.halted = false ∧
    activeChildState t.machine 0 = {({} : ArithmeticState) with rr := Function.update (fun _ => 0) 2000 (s.machine.rr 62)} ∧
    ChildInputArrays t.machine parents.length piece.length (s.machine.rm (s.machine.nr 57)) piece ([],[]) ∧
    ChildLogConfigured t.machine ∧ t.machine.nr 40 = t.machine.nr 38 ∧
    t.machine.nr 1 = s.machine.nr 59 ∧ t.machine.nr 2 = s.machine.nr 2 ∧
    t.machine.nr 59 = s.machine.nr 59+1 ∧ t.machine.nr 37 = 0 ∧
    t.machine.nr 28 = s.machine.nr 28+(parents.length+piece.length)*(3*s.machine.nr 12) ∧
    t.machine.nr 58 = s.machine.nr 58+childInputCells parents.length piece.length ∧
    ChildArray t.machine.nm (t.machine.nr 19+4) parents.length parents ∧
    t.machine.nr 19+4+parents.length ≤ s.machine.nr 56 ∧ s.machine.nr 58 ≤ t.machine.nr 19 ∧
    (∀ j, j ∈ ([38,41,56,57,60,61,63] : List ℕ) → t.machine.nr j = s.machine.nr j) ∧
    (∀ i < s.machine.nr 58, t.machine.nm i = s.machine.nm i ∧ t.machine.rm i = s.machine.rm i) ∧
    let head := ledgerRowAddress (s.machine.nr 2) (s.machine.nr 56) (s.machine.nr 59) 0 0
    let d := s.machine.nr 41
    let nat := Function.update (Function.update (Function.update s.machine.nm
      (pieceContextAddress s.machine (s.machine.nr 27)) (s.machine.nr 59)) (head+d) head) (head+d+d) head
    let real := Function.update s.machine.rm (slotAddressOfRegister (atContext s.machine (s.machine.nr 59)) 2000) (s.machine.rr 62)
    (∀ i, s.machine.nr 56 ≤ i → t.machine.nm i = nat i ∧ t.machine.rm i = real i) ∧
    t.machine.rr 62 = s.machine.rr 62 ∧
    SchedulerBirthInputBlock (s.machine.nr 58) (s.machine.nr 58+childInputCells parents.length piece.length)
      parents.length t.machine) := by sorry

end AdaptiveRefresh.Main.Reduction

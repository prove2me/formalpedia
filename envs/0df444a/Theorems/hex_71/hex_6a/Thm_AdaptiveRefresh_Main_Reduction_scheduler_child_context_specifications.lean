-- Prove2me | Theorems.hex_71.hex_6a.Thm_AdaptiveRefresh_Main_Reduction_scheduler_child_context_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_child_context_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T07:28:09.853948+00:00
-- url     : https://prove2.me/theorems/716ac609-0e33-55df-8cb8-d15f130be740
-- title:
--   Correctness of preserving and switching child contexts
-- statement:
--   Child execution uses the recorded register set. Saving and restoring a context preserves its state, other children remain unchanged, and the sampler coefficient can be injected safely.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

set_option autoImplicit false
open VehicleRoutingSurvey.Routing
open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler
open private slotAddressOfRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters
open private destination seedRealRegisterPrefix from Definitions.hex_9f.hex_e8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildContexts

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_child_context_specifications :
  (∀ {small large : List (Bool × ℕ)} {q : ArithmeticState}
    (h : RegistersSupported small q) (includes : ∀ r ∈ small, r ∈ large),
    RegistersSupported large q) ∧
  (∀ (decomposer child : OnlineProgram),
    (true,2000) ∈ switchRegistersWithStrength decomposer child) ∧
  (∀ (decomposer child : OnlineProgram) (r : Bool × ℕ)
    (mem : r ∈ switchRegisters decomposer child),
    r ∈ switchRegistersWithStrength decomposer child) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r : ℕ)
    («protected» : ∀ op, P[s.machine.pc]? = some op → destination op ≠ some (false,r)),
    (onlineStep P n m b T ε G dec S ω s).machine.nr r = s.machine.nr r) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (r ticks : ℕ)
    («protected» : ∀ i < ticks, let q := (onlineStep P n m b T ε G dec S ω)^[i] s
      ∀ op, P[q.machine.pc]? = some op → destination op ≠ some (false,r)),
    ((onlineStep P n m b T ε G dec S ω)^[ticks] s).machine.nr r = s.machine.nr r) ∧
  (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ)
    (initial : InteractionState) (supported : RegistersSupported regs initial.machine) (k : ℕ),
    RegistersSupported regs ((onlineStep P n m b T ε G dec S ω)^[k] initial).machine) ∧
  (∀ (P : OnlineProgram) (regs : List (Bool × ℕ))
    (tracked : ∀ op ∈ P, ∀ r, destination op = some r → r ∈ regs)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ),
    RegistersSupported regs (interaction P n m b T ε G dec S ω k).machine) ∧
  (∀ (decomposer child P : OnlineProgram)
    (which : P = decomposer ∨ P = child)
    (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool) (S : Strategy) (ω : ℕ → ℝ) (k : ℕ),
    RegistersSupported (switchRegisters decomposer child) (interaction P n m b T ε G dec S ω k).machine) ∧
  (∀ {regs : List (Bool × ℕ)} {s q : ArithmeticState}
    (parked : StoredChild regs s q),
    readOutput (activeChildState s q.pc) = readOutput q) ∧
  (∀ (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (nat : contextBankView s.nm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0)
    (real : contextBankView s.rm (s.nr 56) (s.nr 2) (s.nr 1) = fun _ => 0),
    StoredChild regs s ({} : ArithmeticState)) ∧
  (∀ {regs : List (Bool × ℕ)} {s q : ArithmeticState}
    (old : StoredChild regs s q) (r : ℕ) (x : ℝ)
    (used : (true,r) ∈ regs) (fits : s.nr 1 < 2^s.nr 2),
    StoredChild regs {s with rm := Function.update s.rm (slotAddressOfRegister s r) x}
      {q with rr := Function.update q.rr r x}) ∧
  (∀ {regs : List (Bool × ℕ)} (r : ℕ) (s q : ArithmeticState)
    (hp : s.pc = 0) (hl : s.halted = false) (old : StoredChild regs s q)
    (used : (true,r) ∈ regs) (fits : s.nr 1 < 2^s.nr 2),
    let code := seedRealRegisterCode r
    let t := (arithmeticStep code)^[4*s.nr 2+11] s
    t.pc = code.length ∧ t.halted = false ∧
      StoredChild regs t {q with rr := Function.update q.rr r (s.rr 62)} ∧ ChildRunFrame s t ∧
      (∀ j ≥ 64, t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
      t.nm = s.nm ∧ t.rm = Function.update s.rm (slotAddressOfRegister s r) (s.rr 62) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 8 < j → t.nr j = s.nr j)) ∧
  (∀ (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = leading.length) (hl : s.halted = false)
    (old : RegistersSupported regs (activeChildState s 0)) (saved : StoredChild regs s q),
    let P := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    activeChildState t q.pc = q) ∧
  (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState}
    (stored : StoredChild regs s q)
    (slot : t.nr 1 = s.nr 1) (bits : t.nr 2 = s.nr 2) (floor : t.nr 56 = s.nr 56)
    (nat : t.nm = s.nm) (real : t.rm = s.rm),
    StoredChild regs t q) ∧
  (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (base : t.nr 56 = s.nr 56) (bits : t.nr 2 = s.nr 2)
    (nat : contextBankView t.nm (s.nr 56) (s.nr 2) ctx = contextBankView s.nm (s.nr 56) (s.nr 2) ctx)
    (real : contextBankView t.rm (s.nr 56) (s.nr 2) ctx = contextBankView s.rm (s.nr 56) (s.nr 2) ctx),
    StoredChild regs (atContext t ctx) q) ∧
  (∀ {regs : List (Bool × ℕ)} {s t q : ArithmeticState} {ctx : ℕ}
    (saved : StoredChild regs (atContext s ctx) q) (frame : ChildRunFrame s t)
    (small : ctx < 2^s.nr 2) (other : ctx ≠ s.nr 1) (live : 0 < ctx),
    StoredChild regs (atContext t ctx) q) ∧
  (∀ (leading trailing : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s : ArithmeticState) (pc : ℕ) (hp : s.pc = leading.length) (hl : s.halted = false)
    (hc : s.nr 1 < 2^s.nr 2) (supported : RegistersSupported regs (activeChildState s pc)),
    let P := leading ++ saveChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep P)^[regs.length*(4*s.nr 2+11)] s
    StoredChild regs t (activeChildState s pc) ∧ ChildRunFrame s t) ∧
  (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (schedulerParkCode base regs).length = 14*regs.length+24) ∧
  (∀ (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s : ArithmeticState) (childPC : ℕ) (hp : s.pc = pre.length) (hl : s.halted = false)
    (fits : s.nr 1 < 2^s.nr 2) (supported : RegistersSupported regs (activeChildState s childPC))
    (prefixRoom : metadataHead s+9 ≤ s.nr 56),
    let P := pre ++ schedulerParkCode pre.length regs ++ post
    let ticks := regs.length*(4*s.nr 2+11)+24
    let t := (arithmeticStep P)^[ticks] s
    t.pc = pre.length+14*regs.length+24 ∧ t.halted = false ∧
      StoredChild regs t (activeChildState s childPC) ∧
      (∀ j : Fin 9, t.nm (metadataHead s+j.val) = s.nr (childMetadataRegisters[j.val]'j.isLt)) ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 17 ≤ j → t.nr j = s.nr j) ∧
      (∀ i < s.nr 56, i < metadataHead s ∨ metadataHead s+9 ≤ i → t.nm i = s.nm i ∧ t.rm i = s.rm i) ∧
      (∀ i, 0 < s.nr 1 → (∀ k, i ≠ 8*k+5) →
        contextBankView t.nm (s.nr 56) (s.nr 2) 0 i = contextBankView s.nm (s.nr 56) (s.nr 2) 0 i ∧
        contextBankView t.rm (s.nr 56) (s.nr 2) 0 i = contextBankView s.rm (s.nr 56) (s.nr 2) 0 i) ∧
      (∀ i, 0 < s.nr 1 → let a := contextAddress (s.nr 2) 0 (s.nr 56+8*i+5)
        a < s.nr 40 → t.nm a = s.nm a) ∧
      (∀ ctx < 2^s.nr 2, ctx ≠ s.nr 1 → 0 < ctx → ∀ i,
        contextBankView t.nm (s.nr 56) (s.nr 2) ctx i = contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
        contextBankView t.rm (s.nr 56) (s.nr 2) ctx i = contextBankView s.rm (s.nr 56) (s.nr 2) ctx i) ∧
      t.rr 62 = s.rr 62) ∧
  (∀ (pre post : List ArithmeticInstruction) (regs : List (Bool × ℕ))
    (s q : ArithmeticState) (hp : s.pc = pre.length) (hl : s.halted = false)
    (parked : StoredChild regs s q) (supported : RegistersSupported regs (activeChildState s 0)),
    let P := pre ++ schedulerMountCode pre.length regs ++ post
    let t := (arithmeticStep P)^[24+regs.length*(4*s.nr 2+11)] s
    t.pc = pre.length+24+14*regs.length ∧ t.halted = false ∧ activeChildState t q.pc = q ∧
      (∀ j : Fin 9, t.nr (childMetadataRegisters[j.val]'j.isLt) = s.nm (metadataHead s+j.val)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ j, j = 1 ∨ j = 2 ∨ 10 ≤ j ∧ j < 64 → j ∉ childMetadataRegisters → t.nr j = s.nr j) ∧
      t.rr 62 = s.rr 62) := by sorry

end AdaptiveRefresh.Main.Reduction

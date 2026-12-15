-- Prove2me | Theorems.hex_b2.hex_f5.Thm_AdaptiveRefresh_Main_Reduction_child_compiler_specifications
-- name    : AdaptiveRefresh.Main.Reduction.child_compiler_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T21:03:37.473978+00:00
-- url     : https://prove2.me/theorems/b2f50d75-449f-5b1e-b912-33a3adddcd5f
-- title:
--   Indexed read and register framing specifications for child compilation
-- statement:
--   An embedded indexed read returns the selected value within bounds and zero otherwise. The read preserves the stated machine state and memory, with a cost of two or four steps. Instructions preserve registers they do not write.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private writtenRegister from Definitions.hex_d9.hex_1d.Def_AdaptiveRefresh_Main_Reduction_ChildCompiler

namespace AdaptiveRefresh.Main.Reduction

theorem child_compiler_specifications :
  (∀ (realField : Bool) (base len dst address : ℕ)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false),
    let i := s.nr (childReg address)
    let inside := i < s.nr len
    let f := (arithmeticStep (virtualReadCode realField 0 base len dst address))^[if inside then 4 else 2] s
    f.pc = 5 ∧ f.halted = false ∧ f.nm = s.nm ∧ f.rm = s.rm ∧
      (if realField then f.rr (childReg dst) = (if inside then s.rm (s.nr base + i) else 0)
       else f.nr (childReg dst) = (if inside then s.nm (s.nr base + i) else 0))) ∧
  (∀ (field : Bool) (base len dst address pc : ℕ)
    (s : ArithmeticState) (hp : s.pc = 0) (hh : s.halted = false),
    let i := s.nr (childReg address)
    let valid := i < s.nr len
    let u := (arithmeticStep (virtualReadCode field 0 base len dst address))^[if valid then 4 else 2] s
    let q := virtualState s (pc+1)
    virtualState u (pc+1) =
      if field then {q with rr := Function.update q.rr dst (if valid then s.rm (s.nr base+i) else 0)}
      else {q with nr := Function.update q.nr dst (if valid then s.nm (s.nr base+i) else 0)}) ∧
  (∀ (field : Bool) (start base len dst address : ℕ),
    (virtualReadCode field 0 base len dst address).map (relocateBranch start) =
      virtualReadCode field start base len dst address) ∧
  (∀ (leading trailing : OnlineProgram) (field : Bool)
    (base len dst address pc : ℕ) (n m b T : ℕ) (ε : ℝ) (G : Graph) (dec : Bool)
    (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState)
    (hp : s.machine.pc = leading.length) (hh : s.machine.halted = false) (hd : s.done = false),
    let i := s.machine.nr (childReg address)
    let inside := i < s.machine.nr len
    let cost := if inside then 4 else 2
    let u := (onlineStep (leading ++ (virtualReadCode field leading.length base len dst address).map .core ++ trailing)
      n m b T ε G dec S ω)^[cost] s
    let q := virtualState s.machine (pc+1)
    u.machine.pc = leading.length+5 ∧ u.work = s.work+cost ∧
    u.machine.nm = s.machine.nm ∧ u.machine.rm = s.machine.rm ∧ u.history = s.history ∧
    u.G = s.G ∧ u.message = s.message ∧ u.outputs = s.outputs ∧ u.done = false ∧
    (virtualState u.machine (pc+1) =
      if field then
        {q with
          rr := Function.update q.rr dst (if inside then s.machine.rm (s.machine.nr base+i) else 0)}
      else
        {q with
          nr := Function.update q.nr dst (if inside then s.machine.nm (s.machine.nr base+i) else 0)}) ∧
    (∀ j < 64, j ≠ 31 → u.machine.nr j = s.machine.nr j) ∧
    (∀ j < 64, u.machine.rr j = s.machine.rr j)) ∧
  (∀ (program : List ArithmeticInstruction) (field : Bool)
    (reg : ℕ) (h : ∀ op ∈ program, writtenRegister op ≠ some (field,reg))
    (s : ArithmeticState) (ticks : ℕ),
    let u := (arithmeticStep program)^[ticks] s
    if field then u.rr reg = s.rr reg else u.nr reg = s.nr reg) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (dst : ℕ)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (h : P[s.machine.pc]? = some (.uniform dst)),
    let x := ω s.history.2.2.length
    onlineStep P n m b T ε G d S ω s = {s with
      machine := {s.machine with
        pc := s.machine.pc+1
        rr := Function.update s.machine.rr dst x}
      work := s.work+1
      history := (s.history.1, s.history.2.1, s.history.2.2 ++ [x])}) ∧
  (∀ (P : OnlineProgram) (n m b T : ℕ) (ε : ℝ) (G : Graph)
    (d : Bool) (S : Strategy) (ω : ℕ → ℝ) (s : InteractionState) (op : ArithmeticInstruction)
    (hd : s.done = false) (hh : s.machine.halted = false)
    (hf : P[s.machine.pc]? = some (.core op)),
    onlineStep P n m b T ε G d S ω s = {s with
      machine := arithmeticStep (onlineCoreCode P) s.machine
      work := s.work+1}) := by sorry

end AdaptiveRefresh.Main.Reduction

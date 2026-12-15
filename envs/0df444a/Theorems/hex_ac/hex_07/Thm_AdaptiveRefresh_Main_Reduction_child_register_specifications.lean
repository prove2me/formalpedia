-- Prove2me | Theorems.hex_ac.hex_07.Thm_AdaptiveRefresh_Main_Reduction_child_register_specifications
-- name    : AdaptiveRefresh.Main.Reduction.child_register_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T21:09:18.80357+00:00
-- url     : https://prove2.me/theorems/ac0769c9-c182-5f9a-8b65-75b28b03faf4
-- title:
--   Correctness of saving and restoring child registers
-- statement:
--   The save and restore routines preserve the specified registers and memory. Restoring a context after a save recovers its register values from the designated cells.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

open private contextAccess from Definitions.hex_da.hex_64.Def_AdaptiveRefresh_Main_Reduction_SchedulerMemory
open private shiftPC from Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks

open private naturalDestination realDestination slotAddressOfRegister writeSavedRegister from Definitions.hex_db.hex_c8.Def_AdaptiveRefresh_Main_Reduction_ChildRegisters

namespace AdaptiveRefresh.Main.Reduction

theorem child_register_specifications :
  (∀ (reg address : ℕ),
    savedRegisterCell reg ≠ childDataCell address) ∧
  (∀ (s : ArithmeticState) (reg : ℕ)
    (hpc : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (childDataAddressCode reg))^[4] s
    t.pc = 4 ∧ t.halted = false ∧
      t.nr 0 = s.nr 56 + childDataCell (s.nr (childReg reg)) ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      ∀ i, i ≠ 0 → i ≠ 5 → t.nr i = s.nr i) ∧
  (∀ (realBank : Bool) (reg : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (registerLoadCode realBank reg))^[4 * s.nr 2 + 11] s
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
    t.pc = 14 ∧ t.halted = false ∧ t.nm = s.nm ∧ t.rm = s.rm ∧
      (if realBank then t.rr (childReg reg) = s.rm addr else t.nr (childReg reg) = s.nm addr)) ∧
  (∀ (realBank : Bool) (reg : ℕ) (s : ArithmeticState)
    (hp : s.pc = 0) (hh : s.halted = false),
    let t := (arithmeticStep (registerStoreCode realBank reg))^[4 * s.nr 2 + 11] s
    let addr := contextAddress (s.nr 2) (s.nr 1) (s.nr 56 + savedRegisterCell reg)
    t.pc = 14 ∧ t.halted = false ∧
      t.nm = (if realBank then s.nm else Function.update s.nm addr (s.nr (childReg reg))) ∧
      t.rm = (if realBank then Function.update s.rm addr (s.rr (childReg reg)) else s.rm)) ∧
  (∀ {realBank : Bool} {reg r : ℕ}
    (s : ArithmeticState) (ticks : ℕ) (hr : r = 1 ∨ r = 2 ∨ 8 ≤ r),
    let t := (arithmeticStep (registerStoreCode realBank reg))^[ticks] s
    t.nr r = s.nr r ∧ t.rr r = s.rr r) ∧
  (∀ (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false),
    let p := leading ++ saveChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    let banks := regs.foldl (writeSavedRegister s) (s.nm, s.rm)
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = banks.1 ∧ t.rm = banks.2 ∧
      ∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r → t.nr r = s.nr r ∧ t.rr r = s.rr r) ∧
  (∀ {realBank : Bool} {reg r : ℕ}
    (s : ArithmeticState) (ticks : ℕ) (hr : r = 1 ∨ r = 2 ∨ 8 ≤ r),
    let t := (arithmeticStep (registerLoadCode realBank reg))^[ticks] s
    ((realBank = false → childReg reg ≠ r) → t.nr r = s.nr r) ∧
    ((realBank = true → childReg reg ≠ r) → t.rr r = s.rr r)) ∧
  (∀ (base : ℕ) (regs : List (Bool × ℕ)),
    (restoreChildRegistersCode base regs).length = 14*regs.length) ∧
  (∀ (leading trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false),
    let p := leading ++ restoreChildRegistersCode leading.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * s.nr 2 + 11)] s
    t.pc = leading.length + 14 * regs.length ∧ t.halted = false ∧
      t.nm = s.nm ∧ t.rm = s.rm ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (false, reg) ∈ regs → childReg reg ≠ r) → t.nr r = s.nr r) ∧
      (∀ r, r = 1 ∨ r = 2 ∨ 8 ≤ r →
        (∀ reg, (true, reg) ∈ regs → childReg reg ≠ r) → t.rr r = s.rr r) ∧
      (∀ reg, (false, reg) ∈ regs → t.nr (childReg reg) = s.nm (slotAddressOfRegister s reg)) ∧
      (∀ reg, (true, reg) ∈ regs → t.rr (childReg reg) = s.rm (slotAddressOfRegister s reg))) ∧
  (∀ (leading between trailing : List ArithmeticInstruction)
    (regs : List (Bool × ℕ)) (s u : ArithmeticState)
    (hp : s.pc = leading.length) (hh : s.halted = false)
    (hu : u.pc = (leading ++ saveChildRegistersCode leading.length regs ++ between).length)
    (huh : u.halted = false)
    (hAddress : ∀ r, slotAddressOfRegister u r = slotAddressOfRegister s r)
    (hNat : ∀ r, (false, r) ∈ regs → u.nm (slotAddressOfRegister s r) =
      ((arithmeticStep (leading ++ saveChildRegistersCode leading.length regs ++ between))^[
        regs.length * (4 * s.nr 2 + 11)] s).nm (slotAddressOfRegister s r))
    (hReal : ∀ r, (true, r) ∈ regs → u.rm (slotAddressOfRegister s r) =
      ((arithmeticStep (leading ++ saveChildRegistersCode leading.length regs ++ between))^[
        regs.length * (4 * s.nr 2 + 11)] s).rm (slotAddressOfRegister s r)),
    let savePrefix := leading ++ saveChildRegistersCode leading.length regs ++ between
    let p := savePrefix ++ restoreChildRegistersCode savePrefix.length regs ++ trailing
    let t := (arithmeticStep p)^[regs.length * (4 * u.nr 2 + 11)] u
    (∀ r, (false, r) ∈ regs → t.nr (childReg r) = s.nr (childReg r)) ∧
    (∀ r, (true, r) ∈ regs → t.rr (childReg r) = s.rr (childReg r))) := by sorry

end AdaptiveRefresh.Main.Reduction

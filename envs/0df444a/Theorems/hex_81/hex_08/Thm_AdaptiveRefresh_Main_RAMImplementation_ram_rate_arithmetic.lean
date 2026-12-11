-- Prove2me | Theorems.hex_81.hex_08.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_arithmetic
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:54:00.425905+00:00
-- url     : https://prove2.me/theorems/8108c301-e372-518d-a3f0-2e3ed10b47a7
-- title:
--   Logarithm and integer conversion kernels
-- statement:
--   The logarithm kernel computes the integer base-two logarithm and its real cast. The conversion kernel returns the real value of a bounded natural register, with explicit clock and register bounds for both.

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_rate_arithmetic :
    (∀ (M : ℕ) (hM : 1 ≤ M) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0) (h15 : s.nr 15 = M),
    ∃ steps ≤ 6 * (M.log2 + 1) + 5,
      let a := (arithmeticStep log2Kernel)^[steps] s
      a.pc = 11 ∧ a.halted = false ∧ a.nr 16 = M.log2 ∧ a.rr 60 = (M.log2 : ℝ) ∧
      (∀ r, r < 16 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 61 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm) ∧
    (∀ (depth x : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h13 : s.nr 13 = depth) (h15 : s.nr 15 = x)
    (hx : x < 2 ^ (depth + 1)),
    ∃ steps ≤ 3 + (depth + 1) * (5 * depth + 10),
      let a := (arithmeticStep natToRealKernel)^[steps] s
      a.pc = 17 ∧ a.halted = false ∧ a.rr 60 = (x : ℝ) ∧
      (∀ r, r < 15 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm) := by sorry

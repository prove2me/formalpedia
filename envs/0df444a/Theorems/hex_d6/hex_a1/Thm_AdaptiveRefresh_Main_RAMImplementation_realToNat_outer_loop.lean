-- Prove2me | Theorems.hex_d6.hex_a1.Thm_AdaptiveRefresh_Main_RAMImplementation_realToNat_outer_loop
-- name    : AdaptiveRefresh.Main.RAMImplementation.realToNat_outer_loop
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:24:04.515014+00:00
-- url     : https://prove2.me/theorems/d6a108f2-95e6-5d75-9507-d5a093e8e168
-- title:
--   realToNat_outer_loop
-- statement:
--   The bounded real-to-natural conversion loop computes its integral result within its stated cost and preserves caller memory.

import Definitions.hex_f7.hex_e7.Def_AdaptiveRefresh_Main_RAMProgram
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.realToNat_outer_loop (i rem acc : ℕ) (s : ArithmeticState)
    (hpc : s.pc = 3) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h16 : s.nr 16 = 1) (h17 : s.nr 17 = i)
    (h40 : s.nr 40 = acc) (h60 : s.rr 60 = (rem : ℝ))
    (hrem : rem < 2 ^ (i + 1)) :
    ∃ steps ≤ (i + 1) * (5 * i + 10),
      let a := (arithmeticStep realToNatKernel)^[steps] s
      a.pc = 17 ∧ a.halted = false ∧
      a.nr 40 = acc + rem ∧
      (∀ r, r < 16 ∨ (20 ≤ r ∧ r ≠ 40) → a.nr r = s.nr r) ∧
      (∀ r, r ≠ 60 → r ≠ 64 → a.rr r = s.rr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by sorry

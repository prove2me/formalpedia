-- Prove2me | Theorems.hex_c5.hex_a2.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_rate_dispatch
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_rate_dispatch
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:57:30.117462+00:00
-- url     : https://prove2.me/theorems/c5a20fe8-2ad0-5b02-a09d-4555065fc153
-- title:
--   Clipped sampling-rate dispatch in RAM
-- statement:
--   The rate kernel computes the sampling rate from the capacity, maximum degree and accuracy and branches on whether the rate is one, within its clock budget.

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_rate_dispatch (K m D : ℕ) (η : ℝ) (s : ArithmeticState)
    (hpc : s.pc = 0) (hh : s.halted = false) (h0 : s.nr 0 = 0)
    (hd : s.nr 15 = D) (hm : s.nr 111 = m) (he : s.rr 45 = η)
    (hD : 1 ≤ D) (hDm : D ≤ max 2 m) (hη : 0 < η) :
    let p := budgetSamplingRate K m η D
    ∃ k ≤ 6 * ((max 2 m).log2 + 1) + ((max 2 m).log2 + 1) *
      (5 * (max 2 m).log2 + 10) + 32,
      let a := (arithmeticStep (budgetRateDispatch K))^[k] s
      a.pc = (if p = 1 then 55 else 54) ∧ a.halted = false ∧
      a.rr 40 = (if p = 1 then 1 else 1-p) ∧ a.rr 20 = p⁻¹ ∧
      (∀ r, r < 13 ∨ 20 ≤ r → a.nr r = s.nr r) ∧
      a.nm = s.nm ∧ a.rm = s.rm := by sorry

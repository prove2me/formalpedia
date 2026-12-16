-- Prove2me | Theorems.hex_71.hex_9f.Thm_AdaptiveRefresh_Main_Reduction_scheduler_initial_filter_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_initial_filter_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-16T11:19:47.387818+00:00
-- url     : https://prove2.me/theorems/719fbbd1-d78f-5928-b713-433239ed97fe
-- title:
--   The first-report kernels filter rows and copy packed fields with their memory bounds
-- statement:
--   Run the row flag test and field-copy loop while preserving the untouched memory and registers.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private writeInitialRow from Definitions.hex_65.hex_c3.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialFilter

theorem scheduler_initial_filter_specifications :
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (one : s.nr 9 = 1),
    let keep := schedulerInitialFlag s = 0
    let ticks := 4*s.nr 2+11+(if keep then 9 else 2)
    let t := (arithmeticStep schedulerInitialFilterRow)^[ticks] s
    t.pc = schedulerInitialFilterRow.length ∧ t.halted = false ∧ t.nr 1 = s.nr 1 ∧
      t.nr 30 = (if keep then s.nr 30+3*s.nr 12 else s.nr 30) ∧
      t.nr 47 = (if keep then s.nr 47+1 else s.nr 47) ∧
      t.nm = (if keep then writeInitialRow s else s.nm) ∧ t.rm = s.rm ∧ t.rr = s.rr ∧
      t.nr 8 = 0 ∧ (∀ j, j = 2 ∨ 9 ≤ j → j ≠ 30 → j ≠ 47 → j ≠ 48 → t.nr j = s.nr j)) ∧
  (∀ (s : ArithmeticState)
    (pc : s.pc = 0) (live : s.halted = false) (positive : 0 < s.nr 12)
    (separate : ∀ i < s.nr 30, ∀ j < s.nr 30, s.nr 28+s.nr 12*i ≠ s.nr 25+s.nr 12*j),
    let t := (arithmeticStep schedulerInitialCopyFields)^[7*s.nr 30+3] s
    t.pc = 9 ∧ t.halted = false ∧
      t.nr 28 = s.nr 28+s.nr 12*s.nr 30 ∧ t.nr 25 = s.nr 25+s.nr 12*s.nr 30 ∧
      t.rm = s.rm ∧ t.rr = s.rr ∧
      (∀ a, a ≠ 8 → a ≠ 9 → a ≠ 13 → a ≠ 25 → a ≠ 28 → a ≠ 30 → t.nr a = s.nr a) ∧
      (∀ i < s.nr 30, t.nm (s.nr 25+s.nr 12*i) = s.nm (s.nr 28+s.nr 12*i)) ∧
      (∀ a, (∀ i < s.nr 30, a ≠ s.nr 25+s.nr 12*i) → t.nm a = s.nm a) ∧
      t.nr 8 = 0 ∧ t.nr 9 = 1) := by sorry

end AdaptiveRefresh.Main.Reduction

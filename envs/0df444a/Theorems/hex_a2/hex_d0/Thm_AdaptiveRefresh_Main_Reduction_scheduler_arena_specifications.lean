-- Prove2me | Theorems.hex_a2.hex_d0.Thm_AdaptiveRefresh_Main_Reduction_scheduler_arena_specifications
-- name    : AdaptiveRefresh.Main.Reduction.scheduler_arena_specifications
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-15T21:18:29.332884+00:00
-- url     : https://prove2.me/theorems/a2d044b1-2103-54eb-ab12-ca2fb6baa2ff
-- title:
--   Correctness of scheduler memory and address-width initialization
-- statement:
--   The initialization routine sets the stated address and register values and preserves the reserved high registers.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_4b.hex_7f.Def_AdaptiveRefresh_Main_Reduction_SchedulerArena

set_option autoImplicit false
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

theorem scheduler_arena_specifications :
  (∀ (d ticks j : ℕ) (s : ArithmeticState) (high : 63 ≤ j),
    let t := (arithmeticStep (schedulerArenaCode d))^[ticks] s
    t.nr j = s.nr j ∧ t.rr j = s.rr j) ∧
  (∀ (d : ℕ) (s : ArithmeticState) (hp : s.pc = 0) (hl : s.halted = false),
    let bits := (d+1)*s.nr 2
    let stride := 2^bits
    let t := (arithmeticStep (schedulerArenaCode d))^[d+4+(4*bits+6)+8] s
    t.pc = (schedulerArenaCode d).length ∧ t.halted = false ∧
      t.nr 1 = 1 ∧ t.nr 2 = bits ∧ t.nr 59 = 2 ∧ t.nr 57 = 8*stride ∧
      t.nr 58 = 18*stride ∧ t.nr 56 = 32*stride ∧ t.nm = s.nm ∧ t.rm = s.rm ∧ t.rr = s.rr) := by sorry

end AdaptiveRefresh.Main.Reduction

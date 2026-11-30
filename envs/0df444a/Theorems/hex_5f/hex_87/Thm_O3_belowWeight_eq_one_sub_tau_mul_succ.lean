-- Prove2me | Theorems.hex_5f.hex_87.Thm_O3_belowWeight_eq_one_sub_tau_mul_succ
-- name    : O3.belowWeight_eq_one_sub_tau_mul_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:41.910113+00:00
-- url     : https://prove2.me/theorems/5f87f7cc-acbd-485f-9158-6d53d0a33e0a
-- title:
--   O3: below Weight eq one sub tau mul succ
-- statement:
--   Equivalent multiplicative form of the later weight recurrence.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L44-L50
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L44-L50

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowWeight_eq_one_sub_tau_mul_succ {M tau : ℝ} (htau : tau ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    belowWeight M tau k =
      (1 - tau) * belowWeight M tau (k + 1) := by sorry

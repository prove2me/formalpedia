-- Prove2me | Theorems.hex_d7.hex_1e.Thm_O3_belowWeightIncrement_eq_tau_mul
-- name    : O3.belowWeightIncrement_eq_tau_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:29:48.678204+00:00
-- url     : https://prove2.me/theorems/d71e63a4-a536-5bd9-994f-c04369a617d4
-- title:
--   O3: below Weight Increment eq tau mul
-- statement:
--   For the stationary part of the recurrence, the source increment is
--   exactly `tau * A_(k+1)`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L35-L41
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage4AlgebraRadius.lean#L35-L41

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
set_option autoImplicit true
open O3

theorem O3.belowWeightIncrement_eq_tau_mul {M tau : ℝ} (htau : tau ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    belowWeightIncrement M tau k = tau * belowWeight M tau (k + 1) := by sorry

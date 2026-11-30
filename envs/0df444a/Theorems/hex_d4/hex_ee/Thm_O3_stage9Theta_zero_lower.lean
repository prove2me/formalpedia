-- Prove2me | Theorems.hex_d4.hex_ee.Thm_O3_stage9Theta_zero_lower
-- name    : O3.stage9Theta_zero_lower
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:18.410797+00:00
-- url     : https://prove2.me/theorems/d4ee828b-975a-5ae0-b60e-982c5ed42747
-- title:
--   O3: stage9 Theta zero lower
-- statement:
--   The source endpoint lower bound, now exposed through the Nat-indexed
--   coefficient representation used by Stage 9.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L233-L236
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L233-L236

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Theta_zero_lower {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℝ) / Real.sqrt 2 ≤ stage9Theta n 0 := by sorry

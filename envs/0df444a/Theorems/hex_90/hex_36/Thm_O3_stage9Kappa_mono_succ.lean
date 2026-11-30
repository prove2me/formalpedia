-- Prove2me | Theorems.hex_90.hex_36.Thm_O3_stage9Kappa_mono_succ
-- name    : O3.stage9Kappa_mono_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:20:03.512145+00:00
-- url     : https://prove2.me/theorems/90364fc7-d644-5717-b46c-745f4c9ca6df
-- title:
--   O3: stage9 Kappa mono succ
-- statement:
--   `kappa_i` is nondecreasing on the entire source interval.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L162-L176
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L162-L176

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Kappa_mono_succ {n i : ℕ} (hin : i < n) :
    stage9Kappa n i ≤ stage9Kappa n (i + 1) := by sorry

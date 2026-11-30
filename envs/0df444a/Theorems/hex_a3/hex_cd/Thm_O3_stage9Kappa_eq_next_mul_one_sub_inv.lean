-- Prove2me | Theorems.hex_a3.hex_cd.Thm_O3_stage9Kappa_eq_next_mul_one_sub_inv
-- name    : O3.stage9Kappa_eq_next_mul_one_sub_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:08.506787+00:00
-- url     : https://prove2.me/theorems/a3cd01e4-3850-56cb-a304-db79cec2d21f
-- title:
--   O3: stage9 Kappa eq next mul one sub inv
-- statement:
--   Rearranged delta identity in precisely the form used to update the
--   weighted-gradient partial sum.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L222-L229
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L222-L229

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Kappa_eq_next_mul_one_sub_inv {n i : ℕ} (hin : i < n) :
    stage9Kappa n i =
      stage9Kappa n (i + 1) * (1 - 1 / stage9Theta n i) := by sorry

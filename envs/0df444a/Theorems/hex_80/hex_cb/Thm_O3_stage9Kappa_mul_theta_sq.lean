-- Prove2me | Theorems.hex_80.hex_cb.Thm_O3_stage9Kappa_mul_theta_sq
-- name    : O3.stage9Kappa_mul_theta_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:28:20.668199+00:00
-- url     : https://prove2.me/theorems/80cb32bd-e740-4597-8354-4228eaa47d88
-- title:
--   O3: stage9 Kappa mul theta sq
-- statement:
--   The constant product used at the quadratic telescoping endpoint.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L143-L148
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L143-L148

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Kappa_mul_theta_sq {n i : ℕ} (hi : 1 ≤ i) :
    stage9Kappa n i * (stage9Theta n i) ^ 2 =
      (stage9Theta n 0) ^ 2 / 2 := by sorry

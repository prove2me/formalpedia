-- Prove2me | Theorems.hex_65.hex_94.Thm_O3_stage9Theta_ordinary_equation
-- name    : O3.stage9Theta_ordinary_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:18:22.777955+00:00
-- url     : https://prove2.me/theorems/6594cff6-bce4-537a-9352-b1d990d326a1
-- title:
--   O3: stage9 Theta ordinary equation
-- statement:
--   The ordinary backward equation, valid exactly at `1 <= i < n`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L81-L89
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L81-L89

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Theta_ordinary_equation {n i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    (stage9Theta n i) ^ 2 - stage9Theta n i =
      (stage9Theta n (i + 1)) ^ 2 := by sorry

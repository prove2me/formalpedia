-- Prove2me | Theorems.hex_4f.hex_e9.Thm_O3_stage9Theta_special_equation
-- name    : O3.stage9Theta_special_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:16:56.965392+00:00
-- url     : https://prove2.me/theorems/4fe9a87b-844c-592e-a81d-5523964a4414
-- title:
--   O3: stage9 Theta special equation
-- statement:
--   The source's special doubled first equation.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L92-L98
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage9Theta.lean#L92-L98

import Definitions.hex_f9.hex_af.Def_O3_Euclidean
import Definitions.hex_c9.hex_84.Def_O3_Stage9Theta
set_option autoImplicit true
open O3

theorem O3.stage9Theta_special_equation {n : ℕ} (_hn : 1 ≤ n) :
    (stage9Theta n 0) ^ 2 - stage9Theta n 0 =
      2 * (stage9Theta n 1) ^ 2 := by sorry

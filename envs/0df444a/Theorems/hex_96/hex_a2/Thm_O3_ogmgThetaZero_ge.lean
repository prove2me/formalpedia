-- Prove2me | Theorems.hex_96.hex_a2.Thm_O3_ogmgThetaZero_ge
-- name    : O3.ogmgThetaZero_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:12.378806+00:00
-- url     : https://prove2.me/theorems/96a2854d-01b9-43fa-a7c4-445031b66311
-- title:
--   O3: ogmg Theta Zero ge
-- statement:
--   The exact lower bound `theta_0 >= (n+1)/sqrt 2`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L107-L125
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L107-L125

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.ogmgThetaZero_ge {n : ℕ} (hn : 1 ≤ n) :
    (n + 1 : ℝ) / Real.sqrt 2 ≤ ogmgThetaZero n := by sorry

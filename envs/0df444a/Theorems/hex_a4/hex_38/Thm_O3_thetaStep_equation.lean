-- Prove2me | Theorems.hex_a4.hex_38.Thm_O3_thetaStep_equation
-- name    : O3.thetaStep_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:05.069839+00:00
-- url     : https://prove2.me/theorems/a438950d-14a8-54db-aafd-fe4a2bc01bc6
-- title:
--   O3: theta Step equation
-- statement:
--   The O3 construction uses the theta Step equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L38-L43
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L38-L43

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.thetaStep_equation (t : ℝ) :
    (thetaStep t) ^ 2 - thetaStep t = t ^ 2 := by sorry

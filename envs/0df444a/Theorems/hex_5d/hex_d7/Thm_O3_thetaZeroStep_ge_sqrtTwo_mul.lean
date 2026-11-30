-- Prove2me | Theorems.hex_5d.hex_d7.Thm_O3_thetaZeroStep_ge_sqrtTwo_mul
-- name    : O3.thetaZeroStep_ge_sqrtTwo_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:19:36.652581+00:00
-- url     : https://prove2.me/theorems/5dd749b9-fea3-561f-a654-9d1a5f662470
-- title:
--   O3: theta Zero Step ge sqrt Two mul
-- statement:
--   The O3 construction uses the theta Zero Step ge sqrt Two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L93-L104
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L93-L104

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.thetaZeroStep_ge_sqrtTwo_mul {t : ℝ} (_ht : 0 ≤ t) :
    Real.sqrt 2 * t ≤ thetaZeroStep t := by sorry

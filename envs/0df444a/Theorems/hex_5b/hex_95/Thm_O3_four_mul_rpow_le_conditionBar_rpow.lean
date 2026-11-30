-- Prove2me | Theorems.hex_5b.hex_95.Thm_O3_four_mul_rpow_le_conditionBar_rpow
-- name    : O3.four_mul_rpow_le_conditionBar_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:56.59394+00:00
-- url     : https://prove2.me/theorems/5b957b88-33d9-453b-8e30-39e0aed47911
-- title:
--   O3: four mul rpow le condition Bar rpow
-- statement:
--   The O3 construction uses the four mul rpow le condition Bar rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L37-L42
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L37-L42

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.four_mul_rpow_le_conditionBar_rpow (P : AdmissibleInstance d p)
    {a : ℝ} (ha : 0 ≤ a) :
    (4 * P.condition) ^ a ≤ 4 ^ a * P.conditionBar ^ a := by sorry

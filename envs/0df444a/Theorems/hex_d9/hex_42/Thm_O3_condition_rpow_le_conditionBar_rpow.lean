-- Prove2me | Theorems.hex_d9.hex_42.Thm_O3_condition_rpow_le_conditionBar_rpow
-- name    : O3.condition_rpow_le_conditionBar_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:25.953404+00:00
-- url     : https://prove2.me/theorems/d94206b1-095f-423b-8824-1a8ead7de3b0
-- title:
--   O3: condition rpow le condition Bar rpow
-- statement:
--   The O3 construction uses the condition rpow le condition Bar rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L32-L35
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L32-L35

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.condition_rpow_le_conditionBar_rpow (P : AdmissibleInstance d p)
    {a : ℝ} (ha : 0 ≤ a) :
    P.condition ^ a ≤ P.conditionBar ^ a := by sorry

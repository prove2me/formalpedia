-- Prove2me | Theorems.hex_49.hex_ef.Thm_O3_admissible_M0_le_L
-- name    : O3.admissible_M0_le_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:30:43.927004+00:00
-- url     : https://prove2.me/theorems/49ef7853-38b6-5ce4-90af-6b84a05ff11f
-- title:
--   O3: admissible M0 le L
-- statement:
--   The O3 construction uses the admissible M0 le L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L155-L162
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L155-L162

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.admissible_M0_le_L (P : AdmissibleInstance d p) : P.M0 ≤ P.L := by sorry

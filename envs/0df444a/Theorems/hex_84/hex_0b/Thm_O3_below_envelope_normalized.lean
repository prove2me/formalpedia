-- Prove2me | Theorems.hex_84.hex_0b.Thm_O3_below_envelope_normalized
-- name    : O3.below_envelope_normalized
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:52:30.017017+00:00
-- url     : https://prove2.me/theorems/840b5871-b8d4-56cb-a049-c9e70fc59624
-- title:
--   O3: below envelope normalized
-- statement:
--   The O3 construction uses the below envelope normalized property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L236-L276
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage11RConditionBar.lean#L236-L276

import Definitions.hex_63.hex_fd.Def_O3_Stage11Amortization
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_72.hex_99.Def_O3_Stage11RConditionBar
set_option autoImplicit true
open O3

theorem O3.below_envelope_normalized (P : AdmissibleInstance d p)
    {pre total A : ℝ} (hA : 0 ≤ A)
    (henvelope : total ≤ pre + A * belowWrapperWeight (4 * P.condition))
    (hprefix : pre ≤ anchorPrefixConstant *
      Real.log (Real.exp 1 + P.L / P.M0)) :
    total ≤ (anchorPrefixConstant + 4 * A) *
        (P.conditionBar ^ (1 / 2 : ℝ)) *
          Real.log (Real.exp 1 + P.conditionBar) +
      (anchorPrefixConstant + 4 * A) *
        Real.log (Real.exp 1 + P.L / P.M0) := by sorry

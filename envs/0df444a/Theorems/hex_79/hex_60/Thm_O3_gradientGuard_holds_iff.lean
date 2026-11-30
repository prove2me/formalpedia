-- Prove2me | Theorems.hex_79.hex_60.Thm_O3_gradientGuard_holds_iff
-- name    : O3.gradientGuard_holds_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:32:19.031674+00:00
-- url     : https://prove2.me/theorems/7960d951-78a7-5f82-afce-e88ad039a198
-- title:
--   O3: gradient Guard holds iff
-- statement:
--   The O3 construction uses the gradient Guard holds iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L87-L90
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L87-L90

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
open O3

theorem O3.gradientGuard_holds_iff (gradDiff stepNorm M : ℝ) :
    (gradientGuard gradDiff stepNorm M).Holds ↔
      gradDiff ≤ M * stepNorm := by sorry

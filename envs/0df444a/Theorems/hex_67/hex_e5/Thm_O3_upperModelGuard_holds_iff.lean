-- Prove2me | Theorems.hex_67.hex_e5.Thm_O3_upperModelGuard_holds_iff
-- name    : O3.upperModelGuard_holds_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:14.853603+00:00
-- url     : https://prove2.me/theorems/67e57d00-c491-55c5-989a-450f66844956
-- title:
--   O3: upper Model Guard holds iff
-- statement:
--   The O3 construction uses the upper Model Guard holds iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L82-L85
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L82-L85

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
open O3

theorem O3.upperModelGuard_holds_iff (fx fy linear stepSq M : ℝ) :
    (upperModelGuard fx fy linear stepSq M).Holds ↔
      fy ≤ fx + linear + (M / 2) * stepSq := by sorry

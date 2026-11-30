-- Prove2me | Theorems.hex_56.hex_30.Thm_O3_interpolationGuard_holds_iff
-- name    : O3.interpolationGuard_holds_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:21:33.489768+00:00
-- url     : https://prove2.me/theorems/5630ae09-1340-4c57-944d-c80e7e28ae9c
-- title:
--   O3: interpolation Guard holds iff
-- statement:
--   The O3 construction uses the interpolation Guard holds iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L92-L95
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Oracle.lean#L92-L95

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
open O3

theorem O3.interpolationGuard_holds_iff (fi fj pairing gradDiffSq M : ℝ) :
    (interpolationGuard fi fj pairing gradDiffSq M).Holds ↔
      0 ≤ fi - fj - pairing - gradDiffSq / (2 * M) := by sorry

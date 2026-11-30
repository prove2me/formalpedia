-- Prove2me | Theorems.hex_9e.hex_4b.Thm_O3_euclideanTrialCallBudget_diagonal
-- name    : O3.euclideanTrialCallBudget_diagonal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:24:31.552528+00:00
-- url     : https://prove2.me/theorems/9e4b8533-6f7a-4884-a34a-c1c2258c8a38
-- title:
--   O3: euclidean Trial Call Budget diagonal
-- statement:
--   The O3 construction uses the euclidean Trial Call Budget diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L132-L135
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean#L132-L135

import Definitions.hex_e0.hex_87.Def_O3_Oracle
import Definitions.hex_f9.hex_af.Def_O3_Euclidean
set_option autoImplicit true
open O3

theorem O3.euclideanTrialCallBudget_diagonal (n : ℕ) :
    euclideanTrialCallBudget n n = 3 * n + 1 := by sorry

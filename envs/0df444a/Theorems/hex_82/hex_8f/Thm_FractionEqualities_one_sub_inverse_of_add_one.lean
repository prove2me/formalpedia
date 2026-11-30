-- Prove2me | Theorems.hex_82.hex_8f.Thm_FractionEqualities_one_sub_inverse_of_add_one
-- name    : FractionEqualities.one_sub_inverse_of_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:26.057671+00:00
-- url     : https://prove2.me/theorems/828f312f-3273-5ebd-b516-7ed903ec05f1
-- title:
--   Fraction Equalities: one sub inverse of add one
-- statement:
--   The Fraction Equalities construction uses the one sub inverse of add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L5-L8
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L5-L8

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
set_option autoImplicit true
open FractionEqualities

theorem FractionEqualities.one_sub_inverse_of_add_one {n : ℝ} (hn : n + 1 ≠ 0) :
    1 - 1 / (n + 1) = n / (n + 1) := by sorry

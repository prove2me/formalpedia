-- Prove2me | Theorems.hex_d8.hex_ce.Thm_P2M_FractionEqualities_frac_cancel__32b40195060e
-- name    : P2M_FractionEqualities_frac_cancel__32b40195060e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:10:26.087187+00:00
-- url     : https://prove2.me/theorems/d8ce4ff8-e0fe-509a-8f07-95e37d342e9a
-- title:
--   P2 M Fraction Equalities frac cancel  32b40195060e: P2 M Fraction Equalities frac cancel  32b40195060e
-- statement:
--   The P2 M Fraction Equalities frac cancel  32b40195060e construction uses the P2 M Fraction Equalities frac cancel  32b40195060e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L15-L17
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction_equalities.lean#L15-L17

import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
set_option autoImplicit true
open FractionEqualities

theorem P2M_FractionEqualities_frac_cancel__32b40195060e {a b c : ℝ} (hb : b ≠ 0) : (b / a) * (c / b) = c / a := by sorry

alias «FractionEqualities».«frac_cancel'» := P2M_FractionEqualities_frac_cancel__32b40195060e

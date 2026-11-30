-- Prove2me | Theorems.hex_50.hex_43.Thm_QseriesFormalization_Ch10_ACoeff_ne_zero_norm_support
-- name    : QseriesFormalization.Ch10.ACoeff_ne_zero_norm_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:41:24.848167+00:00
-- url     : https://prove2.me/theorems/50439378-57f6-550c-b196-f8f7a285e198
-- title:
--   Ch10: ACoeff ne zero norm support
-- statement:
--   The Ch10 construction uses the ACoeff ne zero norm support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L117-L129
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L117-L129

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.ACoeff_ne_zero_norm_support (N : Nat) (h : ACoeff N ≠ 0) :
    ∃ x : PhiInt, InL x ∧ PhiInt.norm x = -(10 * ↑N + 1) := by sorry

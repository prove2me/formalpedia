-- Prove2me | Theorems.hex_c3.hex_8a.Thm_QseriesFormalization_Ch10_BCoeff_ne_zero_norm_support
-- name    : QseriesFormalization.Ch10.BCoeff_ne_zero_norm_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:41:54.138522+00:00
-- url     : https://prove2.me/theorems/c38a6367-2ab9-52ea-a4ab-27a0ca954b78
-- title:
--   Ch10: BCoeff ne zero norm support
-- statement:
--   The Ch10 construction uses the BCoeff ne zero norm support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L150-L156
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L150-L156

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.BCoeff_ne_zero_norm_support (N : Nat) (h : BCoeff N ≠ 0) :
    ∃ x : PhiInt, InL x ∧ PhiInt.norm x = -(10 * ↑N + 1) := by sorry

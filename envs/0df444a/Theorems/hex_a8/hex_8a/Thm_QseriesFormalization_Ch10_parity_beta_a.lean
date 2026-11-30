-- Prove2me | Theorems.hex_a8.hex_8a.Thm_QseriesFormalization_Ch10_parity_beta_a
-- name    : QseriesFormalization.Ch10.parity_beta_a
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:26:36.289151+00:00
-- url     : https://prove2.me/theorems/a88a7259-c753-5c40-953d-369c4896c49a
-- title:
--   Ch10: parity beta a
-- statement:
--   The Ch10 construction uses the parity beta a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L67-L71
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L67-L71

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.parity_beta_a (k r : Int) :
    negOnePowInt r = negOnePowInt (r - 2 * k) := by sorry

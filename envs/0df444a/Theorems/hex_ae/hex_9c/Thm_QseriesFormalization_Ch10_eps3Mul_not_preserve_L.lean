-- Prove2me | Theorems.hex_ae.hex_9c.Thm_QseriesFormalization_Ch10_eps3Mul_not_preserve_L
-- name    : QseriesFormalization.Ch10.eps3Mul_not_preserve_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:29:53.534782+00:00
-- url     : https://prove2.me/theorems/ae9c1209-ce6c-5dca-9443-fcb8702bd3dd
-- title:
--   Ch10: eps3 Mul not preserve L
-- statement:
--   The Ch10 construction uses the eps3 Mul not preserve L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L103-L105
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L103-L105

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eps3Mul_not_preserve_L (x : PhiInt) (hx : InL x) :
    ¬ InL (eps3Mul x) := by sorry

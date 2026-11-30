-- Prove2me | Theorems.hex_8e.hex_e2.Thm_QseriesFormalization_Ch10_eps6Mul_preserves_L
-- name    : QseriesFormalization.Ch10.eps6Mul_preserves_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:34:19.48102+00:00
-- url     : https://prove2.me/theorems/8ee26468-0cfa-5620-8a8e-9959f80af701
-- title:
--   Ch10: eps6 Mul preserves L
-- statement:
--   The Ch10 construction uses the eps6 Mul preserves L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L123-L127
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L123-L127

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eps6Mul_preserves_L (x : PhiInt) (hx : InL x) :
    InL (eps6Mul x) := by sorry

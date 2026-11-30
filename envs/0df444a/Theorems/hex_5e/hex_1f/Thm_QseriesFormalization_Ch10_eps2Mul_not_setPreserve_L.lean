-- Prove2me | Theorems.hex_5e.hex_1f.Thm_QseriesFormalization_Ch10_eps2Mul_not_setPreserve_L
-- name    : QseriesFormalization.Ch10.eps2Mul_not_setPreserve_L
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:32:15.416415+00:00
-- url     : https://prove2.me/theorems/5e1f5c69-0ea4-50e6-bec4-4cd5f3e10b8c
-- title:
--   Ch10: eps2 Mul not set Preserve L
-- statement:
--   The Ch10 construction uses the eps2 Mul not set Preserve L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L113-L115
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L113-L115

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eps2Mul_not_setPreserve_L :
    ∃ x : PhiInt, InL x ∧ ¬ InL (eps2Mul x) := by sorry

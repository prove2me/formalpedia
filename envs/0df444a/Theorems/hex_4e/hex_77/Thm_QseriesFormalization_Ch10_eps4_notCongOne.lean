-- Prove2me | Theorems.hex_4e.hex_77.Thm_QseriesFormalization_Ch10_eps4_notCongOne
-- name    : QseriesFormalization.Ch10.eps4_notCongOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:43:38.887581+00:00
-- url     : https://prove2.me/theorems/4e773fa0-58c3-55d7-a5a6-99b981d5b35e
-- title:
--   Ch10: eps4 not Cong One
-- statement:
--   The Ch10 construction uses the eps4 not Cong One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L181-L185
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L181-L185

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eps4_notCongOne :
    ¬ PhiInt.phiDvd c_2sqrt5 (eps4Mul ⟨1, 0⟩ - ⟨1, 0⟩) := by sorry

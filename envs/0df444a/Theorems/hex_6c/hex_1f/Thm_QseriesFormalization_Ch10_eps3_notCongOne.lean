-- Prove2me | Theorems.hex_6c.hex_1f.Thm_QseriesFormalization_Ch10_eps3_notCongOne
-- name    : QseriesFormalization.Ch10.eps3_notCongOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:43:25.720145+00:00
-- url     : https://prove2.me/theorems/6c1f497a-b57d-5ec2-b87f-82ac6a3d7547
-- title:
--   Ch10: eps3 not Cong One
-- statement:
--   The Ch10 construction uses the eps3 not Cong One property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L175-L179
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Algebra.lean#L175-L179

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eps3_notCongOne :
    ¬ PhiInt.phiDvd c_2sqrt5 (eps3Mul ⟨1, 0⟩ - ⟨1, 0⟩) := by sorry

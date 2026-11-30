-- Prove2me | Theorems.hex_80.hex_2c.Thm_QseriesFormalization_Ch10_A_bound_r
-- name    : QseriesFormalization.Ch10.A_bound_r
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T19:36:18.997625+00:00
-- url     : https://prove2.me/theorems/802c051a-d45f-4944-8531-e060c940270f
-- title:
--   Ch10: A bound r
-- statement:
--   The Ch10 construction uses the A bound r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L33-L38
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_NormTheta_Coeff.lean#L33-L38

import Definitions.hex_c3.hex_25.Def_QseriesFormalization_Ch10_NormTheta_Algebra
import Definitions.hex_20.hex_56.Def_QseriesFormalization_Ch10_NormTheta_Coeff
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.A_bound_r (k r : Int) (hk : 0 ≤ k) (hr : 0 ≤ r) (hE : E k r = ↑N) :
    r ≤ 2 * ↑N + 1 := by sorry

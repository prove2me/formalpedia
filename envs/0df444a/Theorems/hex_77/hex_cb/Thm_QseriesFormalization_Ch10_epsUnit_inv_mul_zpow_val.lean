-- Prove2me | Theorems.hex_77.hex_cb.Thm_QseriesFormalization_Ch10_epsUnit_inv_mul_zpow_val
-- name    : QseriesFormalization.Ch10.epsUnit_inv_mul_zpow_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:23:20.60962+00:00
-- url     : https://prove2.me/theorems/77cb4ad5-a481-5f90-ab90-83846f4514d6
-- title:
--   Ch10: eps Unit inv mul zpow val
-- statement:
--   The Ch10 construction uses the eps Unit inv mul zpow val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L83-L88
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L83-L88

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsUnit_inv_mul_zpow_val (m : Int) :
    PhiInt.epsInv * ((epsUnit ^ m : PhiIntˣ) : PhiInt) =
      ((epsUnit ^ (m - 1) : PhiIntˣ) : PhiInt) := by sorry

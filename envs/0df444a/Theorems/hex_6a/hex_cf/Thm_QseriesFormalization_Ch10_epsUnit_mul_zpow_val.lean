-- Prove2me | Theorems.hex_6a.hex_cf.Thm_QseriesFormalization_Ch10_epsUnit_mul_zpow_val
-- name    : QseriesFormalization.Ch10.epsUnit_mul_zpow_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:22:42.029461+00:00
-- url     : https://prove2.me/theorems/6acf6d79-2564-57d3-962d-9fadf1976cea
-- title:
--   Ch10: eps Unit mul zpow val
-- statement:
--   The Ch10 construction uses the eps Unit mul zpow val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L76-L81
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L76-L81

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsUnit_mul_zpow_val (m : Int) :
    PhiInt.eps * ((epsUnit ^ m : PhiIntˣ) : PhiInt) =
      ((epsUnit ^ (m + 1) : PhiIntˣ) : PhiInt) := by sorry

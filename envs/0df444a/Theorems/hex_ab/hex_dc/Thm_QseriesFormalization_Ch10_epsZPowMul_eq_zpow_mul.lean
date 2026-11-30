-- Prove2me | Theorems.hex_ab.hex_dc.Thm_QseriesFormalization_Ch10_epsZPowMul_eq_zpow_mul
-- name    : QseriesFormalization.Ch10.epsZPowMul_eq_zpow_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:46:03.596784+00:00
-- url     : https://prove2.me/theorems/abdc6197-25aa-56b2-94a6-24b0326b2068
-- title:
--   Ch10: eps ZPow Mul eq zpow mul
-- statement:
--   The recursive coordinate action is multiplication by the corresponding
--   integral power of the fundamental unit.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L260-L265
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_UnitClassification.lean#L260-L265

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.epsZPowMul_eq_zpow_mul (m : Int) (x : PhiInt) :
    epsZPowMul m x = (((epsUnit ^ m : PhiIntˣ) : PhiInt) * x) := by sorry

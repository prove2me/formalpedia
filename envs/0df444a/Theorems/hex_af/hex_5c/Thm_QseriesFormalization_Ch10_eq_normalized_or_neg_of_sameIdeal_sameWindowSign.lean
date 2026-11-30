-- Prove2me | Theorems.hex_af.hex_5c.Thm_QseriesFormalization_Ch10_eq_normalized_or_neg_of_sameIdeal_sameWindowSign
-- name    : QseriesFormalization.Ch10.eq_normalized_or_neg_of_sameIdeal_sameWindowSign
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:56:56.306121+00:00
-- url     : https://prove2.me/theorems/af5c1813-936b-54e4-841f-051de30a7d18
-- title:
--   Ch10: eq normalized or neg of same Ideal same Window Sign
-- statement:
--   Any same-sign associate of `x` is one of the two overall signs of the
--   geometrically normalized representative.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L22-L56
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeClassBridge.lean#L22-L56

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.eq_normalized_or_neg_of_sameIdeal_sameWindowSign
    {x y : PhiInt} (c : GeometricSectorCert x)
    (hy : SameWindowSign y) (hxy : sameIdeal x y) :
    y = epsZPowMul (-c.lift) x ∨
      y = -(epsZPowMul (-c.lift) x) := by sorry

-- Prove2me | Theorems.hex_b4.hex_05.Thm_QseriesFormalization_Ch10_exists_prime_BCoeff_iota_classification
-- name    : QseriesFormalization.Ch10.exists_prime_BCoeff_iota_classification
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:42:54.288241+00:00
-- url     : https://prove2.me/theorems/b40585ed-c33c-557e-9496-aae3c957b81a
-- title:
--   Ch10: exists prime BCoeff iota classification
-- statement:
--   Certificate-free existence of a geometric iota classification realizing
--   the coefficient-magnitude theorem for every admissible rational prime.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L216-L225
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L216-L225

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.exists_prime_BCoeff_iota_classification
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    ∃ (x : PhiInt) (c : GeometricSectorCert x),
      PhiInt.norm x = -(p : Int) ∧
      ((BCoeff ((p - 1) / 10)).natAbs = 2 ↔
        iotaCert x c.toSectorCert = 1) := by sorry

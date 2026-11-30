-- Prove2me | Theorems.hex_4f.hex_e2.Thm_QseriesFormalization_Ch10_prime_BCoeff_natAbs_eq_two_iff_iota_one
-- name    : QseriesFormalization.Ch10.prime_BCoeff_natAbs_eq_two_iff_iota_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:33:29.071307+00:00
-- url     : https://prove2.me/theorems/4fe2f6fa-9191-56b4-9f74-18a09c1d0c71
-- title:
--   Ch10: prime BCoeff nat Abs eq two iff iota one
-- statement:
--   The Ch10 construction uses the prime BCoeff nat Abs eq two iff iota one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L101-L111
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L101-L111

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm

set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_BCoeff_natAbs_eq_two_iff_iota_one
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    (BCoeff ((p - 1) / 10)).natAbs = 2 ↔
      iotaCert x c.toSectorCert = 1 := by sorry

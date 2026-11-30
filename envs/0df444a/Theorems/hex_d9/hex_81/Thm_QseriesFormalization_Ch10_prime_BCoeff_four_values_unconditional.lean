-- Prove2me | Theorems.hex_d9.hex_81.Thm_QseriesFormalization_Ch10_prime_BCoeff_four_values_unconditional
-- name    : QseriesFormalization.Ch10.prime_BCoeff_four_values_unconditional
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:37:07.433283+00:00
-- url     : https://prove2.me/theorems/d981e5db-4806-4355-8a90-658e2bde5d76
-- title:
--   Ch10: prime BCoeff four values unconditional
-- statement:
--   The Ch10 construction uses the prime BCoeff four values unconditional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L202-L212
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeCoefficientTheorem.lean#L202-L212

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.prime_BCoeff_four_values_unconditional
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    BCoeff ((p - 1) / 10) ∈ ({-2, -1, 1, 2} : Set Int) := by sorry

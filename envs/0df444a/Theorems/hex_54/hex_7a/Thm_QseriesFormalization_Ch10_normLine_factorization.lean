-- Prove2me | Theorems.hex_54.hex_7a.Thm_QseriesFormalization_Ch10_normLine_factorization
-- name    : QseriesFormalization.Ch10.normLine_factorization
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T21:14:27.597983+00:00
-- url     : https://prove2.me/theorems/547aab09-4d6f-5161-8525-4dc8512d4d68
-- title:
--   Ch10: norm Line factorization
-- statement:
--   The Ch10 construction uses the norm Line factorization property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L37-L48
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_PrimeOrbit.lean#L37-L48

import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
import Definitions.hex_b1.hex_e0.Def_QseriesFormalization_Ch10_OneAtom
import Mathlib.Tactic
import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.normLine_factorization (p : Nat) (t : ZMod p)
    (ht : (5 : ZMod p) = t ^ 2) (x : PhiInt) :
    normLineMinus p t x * normLinePlus p t x =
      4 * ((PhiInt.norm x : Int) : ZMod p) := by sorry

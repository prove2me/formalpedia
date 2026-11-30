-- Prove2me | Theorems.hex_da.hex_4b.Thm_QseriesFormalization_Ch10_exists_negNormPrimeGenerator
-- name    : QseriesFormalization.Ch10.exists_negNormPrimeGenerator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:19:16.478224+00:00
-- url     : https://prove2.me/theorems/da4ba2bf-5c9a-5a7d-b33d-ec795a24e318
-- title:
--   Ch10: exists neg Norm Prime Generator
-- statement:
--   The sign of the generator can be fixed to `-p`: multiplication by `phi`
--   changes the norm sign and preserves integrality.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L253-L260
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L253-L260

import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Definitions.hex_14.hex_a7.Def_QseriesFormalization_Ch10_PhiIntBridge
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic
import Definitions.hex_85.hex_cb.Def_QseriesFormalization_Ch10_SplitPrimeExistence
set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10

theorem QseriesFormalization.Ch10.exists_negNormPrimeGenerator {p : Nat}
    (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    ∃ x : PhiInt, PhiInt.norm x = -(p : Int) := by sorry

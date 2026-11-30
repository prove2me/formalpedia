-- Prove2me | Theorems.hex_4d.hex_b5.Thm_QseriesFormalization_Ch10_exists_splitPrimeGenerator
-- name    : QseriesFormalization.Ch10.exists_splitPrimeGenerator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:20:24.540309+00:00
-- url     : https://prove2.me/theorems/4db5bbc9-cd0b-5212-9fb8-19d33c733749
-- title:
--   Ch10: exists split Prime Generator
-- statement:
--   Every prime congruent to one modulo ten has a norm-`±p` generator.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L233-L246
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L233-L246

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

theorem QseriesFormalization.Ch10.exists_splitPrimeGenerator {p : Nat}
    (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    ∃ π : PhiInt,
      PhiInt.norm π = (p : Int) ∨ PhiInt.norm π = -(p : Int) := by sorry

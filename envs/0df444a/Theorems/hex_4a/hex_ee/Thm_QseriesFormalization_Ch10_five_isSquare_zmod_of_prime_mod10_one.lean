-- Prove2me | Theorems.hex_4a.hex_ee.Thm_QseriesFormalization_Ch10_five_isSquare_zmod_of_prime_mod10_one
-- name    : QseriesFormalization.Ch10.five_isSquare_zmod_of_prime_mod10_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:20:17.001144+00:00
-- url     : https://prove2.me/theorems/4aee9b58-e175-5bac-a933-f038dcc4065f
-- title:
--   Ch10: five is Square zmod of prime mod10 one
-- statement:
--   Five is a quadratic residue modulo every prime congruent to one modulo ten.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L22-L32
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L22-L32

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

theorem QseriesFormalization.Ch10.five_isSquare_zmod_of_prime_mod10_one {p : Nat}
    (hp : Nat.Prime p) (hp10 : p % 10 = 1) :
    IsSquare (5 : ZMod p) := by sorry

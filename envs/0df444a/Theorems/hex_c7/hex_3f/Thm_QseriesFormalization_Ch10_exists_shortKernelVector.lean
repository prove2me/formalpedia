-- Prove2me | Theorems.hex_c7.hex_3f.Thm_QseriesFormalization_Ch10_exists_shortKernelVector
-- name    : QseriesFormalization.Ch10.exists_shortKernelVector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T20:34:43.876603+00:00
-- url     : https://prove2.me/theorems/c73f9fa5-fb66-5de5-8bed-8f86980aa141
-- title:
--   Ch10: exists short Kernel Vector
-- statement:
--   Pigeonhole construction of a short kernel vector.
--
--   Source: https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L72-L129
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_SplitPrimeExistence.lean#L72-L129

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

theorem QseriesFormalization.Ch10.exists_shortKernelVector (p : Nat) (t : ZMod p) (hp : 0 < p) :
    Nonempty (ShortKernelVector p t) := by sorry

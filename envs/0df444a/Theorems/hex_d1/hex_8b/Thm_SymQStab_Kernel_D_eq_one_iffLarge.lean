-- Prove2me | Theorems.hex_d1.hex_8b.Thm_SymQStab_Kernel_D_eq_one_iffLarge
-- name    : SymQStab.Kernel.D_eq_one_iffLarge
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:32:23.777303+00:00
-- url     : https://prove2.me/theorems/d18b91ca-2230-5a73-a8ff-3900bfced276
-- title:
--   D equals 1 exactly on |t| >= 1
-- statement:
--   ## Where the half-order functional equals one
--
--   D(t) = sqrt(1 + sqrt(1 - t^2)) equals 1 exactly when |t| is at least 1.
--
--   This is the correct global statement: for |t| strictly below 1 the inner square root is strictly positive and D is strictly above 1; for |t| = 1 the inner radicand vanishes; and for |t| above 1 the inner radicand is negative, and the square root of a negative number is zero by definition, so D is again exactly 1. The equality case of the endpoint regime uses the boundedness hypothesis |f x| <= 1 to turn this into |f x| = 1.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.D_eq_one_iffLarge :
    ∀ t : ℝ, D t = 1 ↔ 1 ≤ |t| := by
  sorry

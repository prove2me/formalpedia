-- Prove2me | Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge
-- name    : SymQStab.Nine.f9Bridge
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:27:04.093888+00:00
-- url     : https://prove2.me/theorems/4e31b11d-351b-5691-a760-81f95b7f378a
-- title:
--   The exact identity F9 = 256 S9 - 1 linking the two q = 9 potentials
-- statement:
--   ## The bridge between the two $q = 9$ potentials
--
--   For every real $t$,
--
--   $$256\,S_9(t) - 1 = F_9(t) = 36t^2 + 126t^4 + 84t^6 + 9t^8,$$
--
--   where $S_9(t) = \operatorname{Sq}(9,t) = ((1+t)/2)^9 + ((1-t)/2)^9$. This is the exact identity that relates the polynomial potential $F_9$ used in the $q = 9$ statements to the symmetric potential $S_q$ used for the family of exponents $q$; it is the reason the $q = 9$ statements and the $q \in [1,9]$ statements can be transported to each other. In the upstream formalisation it is `YuQ9.SpecSanity.two_five_six_mul_Sq_nine_sub_one`; here it is stated as a platform card because the specification module carries the identity only in prose.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.f9Bridge :
    ∀ t : ℝ, 256 * Sq 9 t - 1 = F9 t := by
  sorry

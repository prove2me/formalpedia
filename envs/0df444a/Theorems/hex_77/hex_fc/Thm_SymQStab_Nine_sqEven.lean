-- Prove2me | Theorems.hex_77.hex_fc.Thm_SymQStab_Nine_sqEven
-- name    : SymQStab.Nine.sqEven
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:02.243019+00:00
-- url     : https://prove2.me/theorems/77fce353-85b5-564f-9b68-8f35b87d3ac7
-- title:
--   The symmetric potential Sq is even
-- statement:
--   ## The symmetric potential $S_q$ is even
--
--   **Toolkit lemma.** $S_q(t) = ((1+t)/2)^q + ((1-t)/2)^q$ is symmetric under $t \mapsto -t$ for every real exponent $q$.
--
--   As with $F_9$, evenness is what lets the $q \in [1,9]$ statements be written with $|\rho|$: the potential depends only on the absolute correlation. The upstream donor is `YuQ9.SpecSanity.Sq_neg` (`YuQ9/SpecSanity.lean:36`). Together with the evenness of $F_9$ this is the hypothesis of the even convex-hull combinator used by the card `SymQStab.Nine.convexEvenLift`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.sqEven :
    (∀ (q t : ℝ), Sq q (-t) = Sq q t) := by
  sorry

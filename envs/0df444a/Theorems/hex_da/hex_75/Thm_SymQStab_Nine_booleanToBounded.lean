-- Prove2me | Theorems.hex_da.hex_75.Thm_SymQStab_Nine_booleanToBounded
-- name    : SymQStab.Nine.booleanToBounded
-- status  : Proved
-- author  : @もち
-- created : 2026-12-11T01:35:01.886284+00:00
-- url     : https://prove2.me/theorems/da75ccfb-4ef5-528e-b1ac-ea37dd034f2b
-- title:
--   Convex-hull lifting from Boolean to bounded functions at $q = 9$
-- statement:
--   If the symmetric $q=9$ stability inequality
--
--   $$\mathbb{E}[F_9(T_\rho f)] \le F_9(|\rho|)$$
--
--   holds for every balanced Boolean function $f : \{-1,1\}^N \to \{-1,1\}$ and every $\rho \in [-1, 1]$, then it also holds for every balanced bounded function $f : \{-1,1\}^N \to [-1, 1]$.
-- source:
--   A. Javanmard, V. Mirrokni and D. P. Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Section 4.1 / Section 4.7

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.booleanToBounded :
    Q9AtNineBoolean → Q9AtNineBounded := by
  sorry

-- Prove2me | Theorems.hex_bb.hex_61.Thm_SymQStab_Nine_interval19Bounded
-- name    : SymQStab.Nine.interval19Bounded
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:26:22.882267+00:00
-- url     : https://prove2.me/theorems/bb61182a-6dbc-59d1-84ed-a9c1a6d61c81
-- title:
--   Corollary 3.6: symmetric q-stability on q in [1, 9]
-- statement:
--   ## The theorem (manuscript Corollary 3.6)
--
--   For every $n \ge 0$, every balanced bounded function $g : \{-1,1\}^n \to [0,1]$, every $\rho \in [-1,1]$ and every $q \in [1,9]$,
--
--   $S^{(\rho)}_{q,\mathrm{sym}}(g) \le \left(\frac{1-\rho}{2}\right)^q + \left(\frac{1+\rho}{2}\right)^q.$
--
--   This closes the whole conjectured range: the endpoint theorems at $q = 1/2$ and $q = 9$ combine, through the $[a,b]$ interval interpolation property for symmetric $q$-stability, to give the inequality on the full interval. It recovers the symmetrised Li–Médard inequality on $(1,2)$ and the balanced Courtade–Kumar inequality in the $q \to 1$ limit.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.interval19Bounded :
    Q9Interval19Bounded := by
  sorry

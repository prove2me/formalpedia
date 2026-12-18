-- Prove2me | Theorems.hex_53.hex_38.Thm_SymQStab_Half_qHalfToOneBounded
-- name    : SymQStab.Half.qHalfToOneBounded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T09:04:13.83924+00:00
-- url     : https://prove2.me/theorems/5338df61-7bfd-51b1-845d-88e1f761e737
-- title:
--   The concave half of Corollary 3.6, $q \in [1/2, 1]$
-- statement:
--   ## The concave half of Corollary 3.6: $q \in [1/2, 1]$
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$, every correlation $\rho$ with $|\rho| \le 1$ and every $q$ with $1/2 \le q \le 1$,
--
--   $$S_q(|\rho|) \le \mathbb{E}[S_q(T_\rho f)].$$
--
--   Here $S_q(t) = ((1+t)/2)^q + ((1-t)/2)^q$ is the symmetric $q$-stability potential and $T_\rho$ is the Bonami–Beckner noise operator. This is the concave half of the corollary: for $q$ in this range the dictators and anti-dictators minimise the averaged potential, so the value $S_q(|\rho|)$ attained by a dictator is the lower bound, and every other balanced bounded function has a larger averaged potential.
--
--   *Formalization Note.* This is proposition `QHalfToOneBounded` (C1) of the trusted specification module `Definitions.Def_SymQStabSpec`, the first half of Corollary 3.6 of Javanmard, Mirrokni and Woodruff.
-- source:
--   Javanmard, Mirrokni and Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Corollary 3.6 part (1) (spec proposition QHalfToOneBounded, C1)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.qHalfToOneBounded : QHalfToOneBounded := by
  sorry

-- Prove2me | Theorems.hex_5c.hex_18.Thm_SymQStab_Nine_q9Bounded
-- name    : SymQStab.Nine.q9Bounded
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T00:26:23.258868+00:00
-- url     : https://prove2.me/theorems/5c18a27a-cfc6-5576-932f-ea543d00f8d4
-- title:
--   Theorem 1.3: symmetric 9-stability for balanced bounded functions
-- statement:
--   ## The theorem (manuscript Theorem 1.3)
--
--   For every $n \ge 0$, every balanced bounded function $g : \{-1,1\}^n \to [0,1]$ and every $\rho \in [-1,1]$,
--
--   $S^{(\rho)}_{9,\mathrm{sym}}(g) = \mathbb{E}\!\left[\bigl(T_\rho g\bigr)^9 + \bigl(1 - T_\rho g\bigr)^9\right] \le \left(\frac{1-\rho}{2}\right)^9 + \left(\frac{1+\rho}{2}\right)^9.$
--
--   At $q = 9$ the map $p \mapsto p^9 + (1-p)^9$ is strictly convex, so concentrated noisy values *raise* it, and the dictators are the extremisers. The exponent $9$ is the exact sharp integer ceiling: at $q = 10$ the three-bit majority function already beats every dictator (Mossel and O'Donnell).
--
--   In the specification this is written with the exact polynomial potential $F_9(t) = 36t^2 + 126t^4 + 84t^6 + 9t^8 = 256\,S_9(t) - 1$, which makes the statement a polynomial one.
--
--   *Formalization Note.* This is the Q9AtNineBounded proposition of the specification; its children are the monotone reduction target of Section 4.7, the exterior claims of Section 4.8, the 37-slab interior partition of Section 4.11, and the sign-reflection and convex-hull-lifting reductions.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.q9Bounded :
    Q9AtNineBounded := by
  sorry

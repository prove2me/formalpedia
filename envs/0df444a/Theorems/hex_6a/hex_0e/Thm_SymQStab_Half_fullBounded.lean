-- Prove2me | Theorems.hex_6a.hex_0e.Thm_SymQStab_Half_fullBounded
-- name    : SymQStab.Half.fullBounded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:26:22.407737+00:00
-- url     : https://prove2.me/theorems/6a0e1a80-c2ed-510b-91e6-51ef36f11cf5
-- title:
--   Theorem 1.2: the symmetric 1/2-stability inequality for balanced bounded functions
-- statement:
--   ## The theorem (manuscript Theorem 1.2)
--
--   For every $n \ge 0$, every balanced bounded function $g : \{-1,1\}^n \to [0,1]$ and every $\rho \in [-1,1]$,
--
--   $$\mathbb{E}\!\left[\sqrt{T_\rho g} + \sqrt{1 - T_\rho g}\right] \ge \sqrt{\frac{1-\rho}{2}} + \sqrt{\frac{1+\rho}{2}}.$$
--
--   Equivalently, in the signed formulation $f = 2g - 1$, the half-order deficit $\Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|)$ with $D(t) = \sqrt{1 + \sqrt{1-t^2}}$ is non-negative. This is the sharp lower endpoint of the symmetric $q$-stability conjecture: at $q = 1/2$ the map $p \mapsto \sqrt p + \sqrt{1-p}$ is strictly concave, so concentrated noisy values *lower* it, and the extremisers are the dictators.
--
--   *Formalization Note.* This is the HalfFullBounded proposition of the specification; its children are the four correlation regimes of Section 4 together with the sign-reflection and convex-hull-lifting reductions of Section 4.1.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.fullBounded :
    HalfFullBounded := by
  sorry

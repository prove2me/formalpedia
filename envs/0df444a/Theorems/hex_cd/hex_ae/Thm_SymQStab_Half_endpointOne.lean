-- Prove2me | Theorems.hex_cd.hex_ae.Thm_SymQStab_Half_endpointOne
-- name    : SymQStab.Half.endpointOne
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:26:25.241734+00:00
-- url     : https://prove2.me/theorems/cdaed193-59b6-542e-bc22-9bcb144f43c5
-- title:
--   The endpoint regime |rho| = 1 for the half-order deficit
-- statement:
--   ## The endpoint regime $|\rho| = 1$ (Section 4.1)
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $|\rho| = 1$,
--
--   $$0 \le \Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|),$$
--
--   with $D(t) = \sqrt{1 + \sqrt{1-t^2}}$, and $\Delta_\rho(f) = 0$ **if and only if** $f$ is Boolean, i.e. takes only the values $\pm 1$.
--
--   At $|\rho| = 1$ the noise operator is the identity up to sign, so $T_\rho f = \pm f$; since $D(t) \ge 1$ everywhere with equality exactly at $|t| = 1$, the endpoint inequality and its equality case are immediate.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.endpointOne :
    HalfEndpointOne := by
  sorry

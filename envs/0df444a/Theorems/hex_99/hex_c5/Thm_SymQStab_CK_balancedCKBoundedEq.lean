-- Prove2me | Theorems.hex_99.hex_c5.Thm_SymQStab_CK_balancedCKBoundedEq
-- name    : SymQStab.CK.balancedCKBoundedEq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T09:05:26.11526+00:00
-- url     : https://prove2.me/theorems/99c5e4e0-0e12-56e0-baa3-203cf65617dc
-- title:
--   Equality cases of the balanced Courtade–Kumar inequality
-- statement:
--   ## Equality cases of the balanced Courtade–Kumar inequality
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$ and every $\rho$ with $0 < |\rho| < 1$,
--
--   $$\mathbb{E}\left[h_2\left(\frac{1+T_\rho f}{2}\right)\right] = h_2\left(\frac{1+|\rho|}{2}\right) \iff f \text{ is a dictator or an anti-dictator}.$$
--
--   Here $h_2$ is the binary entropy in natural logarithms, $h_2(p) = -(p \ln p + (1-p) \ln (1-p))$, and $T_\rho$ is the Bonami–Beckner noise operator. The hypothesis $0 < |\rho| < 1$ is sharp: at $|\rho| = 0$ both sides are $h_2(1/2) = \ln 2$, so equality holds for every $f$ there; and at $|\rho| = 1$ the right-hand side is $h_2(1) = 0$, which the left-hand side attains for every Boolean $f$ — but not for every bounded $f$: for $f \equiv 0$ the left-hand side is $h_2(1/2) = \ln 2 \neq 0$. Only in the interior does equality single out the dictators.
--
--   *Formalization Note.* This is proposition `BalancedCKBoundedEq` (C0e) of the trusted specification module `Definitions.Def_SymQStabSpec`, the equality companion of the balanced Courtade–Kumar inequality, part (2) of Corollary 3.6 of Javanmard, Mirrokni and Woodruff.
-- source:
--   Javanmard, Mirrokni and Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Corollary 3.6 part (2) equality cases (spec proposition BalancedCKBoundedEq, C0e)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.CK.balancedCKBoundedEq : BalancedCKBoundedEq := by
  sorry

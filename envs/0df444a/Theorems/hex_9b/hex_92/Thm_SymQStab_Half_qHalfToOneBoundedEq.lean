-- Prove2me | Theorems.hex_9b.hex_92.Thm_SymQStab_Half_qHalfToOneBoundedEq
-- name    : SymQStab.Half.qHalfToOneBoundedEq
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T09:04:40.771723+00:00
-- url     : https://prove2.me/theorems/9b92d51e-c398-5bf4-9731-d79d2f3f326f
-- title:
--   Equality cases of the concave half, $q \in [1/2, 1)$
-- statement:
--   ## Equality cases of the concave half: $q \in [1/2, 1)$
--
--   For every $n \ge 0$, every balanced bounded $f : \{-1,1\}^n \to [-1,1]$, every $\rho$ with $0 < |\rho| < 1$ and every $q$ with $1/2 \le q < 1$,
--
--   $$\mathbb{E}[S_q(T_\rho f)] = S_q(|\rho|) \iff f \text{ is a dictator or an anti-dictator}.$$
--
--   Here $S_q(t) = ((1+t)/2)^q + ((1-t)/2)^q$ is the symmetric $q$-stability potential and $T_\rho$ is the Bonami–Beckner noise operator. The hypotheses are sharp: at $q = 1$ the potential is identically $1$, so equality holds for every $f$; at $|\rho| = 0$ the noise operator is constant ($T_0 f = 0$ for balanced $f$, since $\sum_x f(x) = 0$), so equality holds there too; and at $|\rho| = 1$ it is the identity, so equality holds for every Boolean $f$ — but not for every bounded $f$: for $f \equiv 0$, $\mathbb{E}[S_q(T_1 f)] = S_q(0) = 2^{1-q} > 1 = S_q(1)$. Only in the interior $0 < |\rho| < 1$, $q < 1$ does equality single out the dictators.
--
--   *Formalization Note.* This is proposition `QHalfToOneBoundedEq` (C1e) of the trusted specification module `Definitions.Def_SymQStabSpec`, the equality companion of the concave half of Corollary 3.6 of Javanmard, Mirrokni and Woodruff.
-- source:
--   Javanmard, Mirrokni and Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Corollary 3.6 part (1) equality cases (spec proposition QHalfToOneBoundedEq, C1e)

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.qHalfToOneBoundedEq : QHalfToOneBoundedEq := by
  sorry

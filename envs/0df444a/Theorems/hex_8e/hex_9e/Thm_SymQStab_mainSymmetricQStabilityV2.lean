-- Prove2me | Theorems.hex_8e.hex_9e.Thm_SymQStab_mainSymmetricQStabilityV2
-- name    : SymQStab.mainSymmetricQStabilityV2
-- status  : Open
-- author  : @pageman
-- created : 2026-12-11T09:05:54.127826+00:00
-- url     : https://prove2.me/theorems/8e9e99e4-6911-5c42-9d18-733a7f501a40
-- title:
--   Symmetric q-stability of Boolean functions on [1/2, 9]: the full Corollary 3.6
-- statement:
--   ## The theorem
--
--   Let the discrete cube be $\{-1,1\}^n$ with the uniform measure, let $T_\rho$ be the Bonami–Beckner noise operator at correlation $\rho$, and let $g : \{-1,1\}^n \to [0,1]$ be balanced, so $\mathbb{E}[g] = 1/2$. Then for every $n \ge 1$ and every $\rho \in [-1,1]$:
--
--   $$S^{(\rho)}_{q,\mathrm{sym}}(g) \:\:=\; \mathbb{E}\!\left[\bigl(T_\rho g\bigr)^q + \bigl(1 - T_\rho g\bigr)^q\right]$$
--
--   * at $q = 1/2$ the quantity $\sqrt{T_\rho g} + \sqrt{1 - T_\rho g}$ is **minimised**, at $\sqrt{(1-\rho)/2} + \sqrt{(1+\rho)/2}$, by the dictators and anti-dictators;
--   * at $q = 9$ the quantity $\bigl(T_\rho g\bigr)^9 + \bigl(1 - T_\rho g\bigr)^9$ is **maximised**, at $\bigl((1-\rho)/2\bigr)^9 + \bigl((1+\rho)/2\bigr)^9$, by the same functions;
--   * for every $q$ in $[1/2, 1)$ the **first (concave)** inequality is the one that holds -
--     the potential is concave there, so the dictators minimise - and for every $q$ in $(1, 9]$ it is
--     the **second (convex)** inequality, matching the target $Q9Interval19Bounded$ on $[1, 9]$.
--
--   For every interior correlation $0 < |\rho| < 1$, equality holds in either endpoint inequality **if and only if** $g$ is a dictator or an anti-dictator. This is the mission goal: it resolves Conjecture 5.16 and Conjecture 1.4 of Yu, and recovers the balanced Courtade–Kumar inequality in the $q \to 1$ limit.
--
--   *Formalization Note.* The statement is the conjunction of the ten headline propositions of the trusted specification module Definitions.Def_SymQStabSpec, which mirror Theorems 1.1, 1.2, 1.3 and Corollary 3.6 of the manuscript. The ten conjuncts are the ten theorem children of this goal card. At $q = 1$ the potential $S_1(t) = (1 + t)/2 + (1 - t)/2 = 1$ is identically $1$, so the inequality is trivially true there; the two non-trivial ranges are $[1/2, 1)$ (concave) and $(1, 9]$ (convex).
-- source:
--   Javanmard, Mirrokni and Woodruff, A Proof of the Symmetric q-Stability Conjecture for Boolean Functions on [1/2, 9], arXiv:2612.11578, Theorems 1.1, 1.2, 1.3 and Corollary 3.6

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.mainSymmetricQStabilityV2 :
    HalfFullBounded ∧ HalfFullBoundedEq ∧
    Q9AtNineBounded ∧ Q9AtNineBoundedEq ∧
    Q9Interval19Bounded ∧ Q9Interval19BoundedEq ∧
    QHalfToOneBounded ∧ QHalfToOneBoundedEq ∧
    BalancedCKBounded ∧ BalancedCKBoundedEq := by
  sorry

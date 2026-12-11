-- Prove2me | Theorems.hex_49.hex_05.Thm_SymQStab_Nine_exteriorStrict
-- name    : SymQStab.Nine.exteriorStrict
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T02:31:42.178933+00:00
-- url     : https://prove2.me/theorems/49051171-bef0-5f44-8d26-0b02ea501d04
-- title:
--   The exterior strict q = 9 inequality (Section 4.8, five claim leaves)
-- statement:
--   ## The exterior strict inequality (Section 4.8)
--
--   For every balanced monotone Boolean non-dictator $g$ on the cube and every $0 < \rho < 1$ with $\rho < 3/20$ or $15/16 < \rho$, the strict $q = 9$ inequality holds:
--
--   $$\mathbb{E}\!\left[F_9(T_\rho g)\] < F_9(\rho).$$
--
--   This is the part of the $q = 9$ proof that lives **outside** the interior interval $[3/20, 15/16]$ of Section 4.11. The manuscript discharges it with **five separate claims**, each an independent leaf:
--
--   1. a **small-correlation claim**: for $0 < \rho \le 3/20$ and a non-dictator $g$;
--   2. a **near-dictator claim**: for $3/20 \le \\rho < 1$, when $g$ is close to a dictator;
--   3. a **low-level-one-weight claim**: for $3/20 \le \rho \le 99/100$ and $W_1(g) \le 2/5$;
--   4. a **high-correlation claim**: for $15/16 \le \rho \le 99/100$, when $g$ is bounded away from a dictator ($\delta_{dict}(g) \ge 1/32$, $\beta \le 15/16$);
--   5. a **high-correlation tail claim**: for $99/100 \le \rho < 1$, when $g$ is bounded away from a dictator ($\delta_{dict}(g) \ge 1/32$, $\beta \le 15/16$).
--
--   Claims 2, 3 and 5 are the ones carrying the finite Fourier certificates: the manuscript's Lean formalisation discharges them from a mid-band Fourier cut, a high-correlation Fourier cut and a high-correlation exclusion, each certified by a finite computer check over the relevant leaf polynomials.
--
--   *Formalization Note.* The exterior strict inequality is **not** a consequence of the interior result of Section 4.11. The manuscript proves the two regions independently, and the exterior side additionally needs the finite Fourier certificates. This card therefore states the exterior conclusion directly, so that the five claim leaves are what a solver must actually discharge. It replaces the earlier card $SymQStab.Nine.exteriorClaims$, whose implication from the interior statement is not something the manuscript proves.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.exteriorStrict :
    ExteriorStrict := by
  sorry

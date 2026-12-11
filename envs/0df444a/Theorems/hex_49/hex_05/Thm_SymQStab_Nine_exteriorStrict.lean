-- Prove2me | Theorems.hex_49.hex_05.Thm_SymQStab_Nine_exteriorStrict
-- name    : SymQStab.Nine.exteriorStrict
-- status  : Open
-- author  : @pageman
-- created : 2026-12-10T02:31:42.178933+00:00
-- url     : https://prove2.me/theorems/49051171-bef0-5f44-8d26-0b02ea501d04
-- title:
--   The exterior strict q = 9 inequality (Section 4.8, six claim leaves)
-- statement:
--   ## The exterior strict inequality (Section 4.8)
--
--   For every balanced monotone Boolean non-dictator $g$ on the cube and every $0 < \rho < 1$ with $\rho < 3/20$ or $15/16 < \rho$, the strict $q = 9$ inequality holds:
--
--   $$\mathbb{E}\!\left[F_9(T_\rho g)\] < F_9(\rho).$$
--
--   This is the part of the $q = 9$ proof that lives **outside** the interior interval $[3/20, 15/16]$ of Section 4.11. The manuscript discharges it with **six separate claims** (Claims 1, 2, 3, 4, 5a and 5b), each an independent leaf. Write $d(g)$ for the Hamming distance from $g$ to the nearest dictator, so that $d(g) = 0$ exactly when $g$ is a dictator: the hypothesis $d(g) \ge 1/32$ says that $g$ is bounded *away* from being a dictator, and $d(g) < 1/32$ says that $g$ is *close* to one:
--
--   1. **Claim 1 (structural cap)**: if the distance $\delta_{dict}(g)$ from $g$ to the nearest dictator satisfies $\delta_{dict}(g) \ge 1/32$, then every singleton correlation $\beta_i \le 15/16$ and $W_1(g) \le 29/32$;
--   2. **Claim 2 (small correlation)**: for $0 < \rho \le 3/20$ and a non-dictator $g$;
--   3. **Claim 3 (near-dictator)**: for $3/20 \le \rho < 1$ and a non-dictator $g$ with $\delta_{dict}(g) < 1/32$, that is, $g$ is close to a dictator;
--   4. **Claim 4 (low level-one weight)**: for $3/20 \le \rho \le 99/100$ and $W_1(g) \le 2/5$;
--   5. **Claim 5a (high correlation)**: for $15/16 \le \rho \le 99/100$ and $\delta_{dict}(g) \ge 1/32$, that is, $g$ is bounded away from being a dictator;
--   6. **Claim 5b (high-correlation tail)**: for $99/100 \le \rho < 1$ and $\delta_{dict}(g) \ge 1/32$.
--
--   Claims 4 and 5a are the ones carrying the finite Fourier certificates: the manuscript's Lean formalisation discharges Claim 4 from the 34-entry mid-band Fourier cut $MidFourierHyp$ and Claim 5a from the 45-entry high-correlation cut $HighRhoFourierCutHyp$ together with the 14-entry high-correlation exclusion $HighRhoFourierExclHyp$, each certified by a finite computer check over the relevant leaf polynomials. Claims 1, 2, 3 and 5b are unconditional. (The three hypotheses are identifiers of the upstream Lean formalisation, not objects of this platform's specification module; upstream discharges all three of them unconditionally.)
--
--   *Formalization Note.* The exterior strict inequality is **not** a consequence of the interior result of Section 4.11. The manuscript proves the two regions independently, and the exterior side additionally needs the finite Fourier certificates. This card therefore states the exterior conclusion directly, so that the six claim leaves are what a solver must actually discharge. It replaces the earlier card $SymQStab.Nine.exteriorClaims$, whose implication from the interior statement is not something the manuscript proves.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.exteriorStrict :
    ExteriorStrict := by
  sorry

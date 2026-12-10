-- Prove2me | Theorems.hex_9b.hex_74.Thm_SymQStab_Expect_const
-- name    : SymQStab.Expect.const
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:05.637627+00:00
-- url     : https://prove2.me/theorems/9b746bcc-2a35-554d-803d-15c698b729ee
-- title:
--   The uniform average of a constant function is that constant
-- statement:
--   ## The average of a constant is that constant
--
--   **Toolkit lemma.** The cube has $2^N$ points, so the uniform average of a constant function is the constant itself.
--
--   This is the fact that ties the denominator $2^N$ of the definition of `expect` to the cardinality of the cube, and it is what makes the endpoint identities work: at $\rho = 0$ the average of any balanced function equals the value at $0$, and at $|\rho| = 1$ the average of a Boolean function equals the value at $1$. The upstream donor is `YuQ9.Bridge.expect_const` (`YuQ9/Bridge/Defs.lean:111`), obtained from `QStab.Fourier.Basic.E_const` (`QStab/Fourier/Basic.lean:79`).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Expect.const :
    (∀ (N : ℕ) (c : ℝ),
      expect (fun _ : Fin N → Bool => c) = c) := by
  sorry

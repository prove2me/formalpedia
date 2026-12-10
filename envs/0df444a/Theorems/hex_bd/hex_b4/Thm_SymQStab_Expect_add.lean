-- Prove2me | Theorems.hex_bd.hex_b4.Thm_SymQStab_Expect_add
-- name    : SymQStab.Expect.add
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:04.672423+00:00
-- url     : https://prove2.me/theorems/bdb4cf3f-b623-51f8-bf6e-1949ea0793db
-- title:
--   The uniform average expect is additive
-- statement:
--   ## The uniform average is additive
--
--   **Toolkit lemma.** For every function $f, g$ on the cube,
--
--   $$\mathbb{E}[f + g] = \mathbb{E}[f] + \mathbb{E}[g].$$
--
--   This is the first of the four structural facts about the uniform average that every expectation-level card in the mission needs. The specification module `Definitions.Def_SymQStabSpec` carries only the *definition* of `expect`, so each card that manipulates an average would otherwise have to re-derive additivity from scratch. The upstream donor is `YuQ9.Bridge.expect_add` (`YuQ9/Bridge/Defs.lean:114`), itself obtained from `QStab.Fourier.Basic.E_add` (`QStab/Fourier/Basic.lean:69`).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Expect.add :
    (∀ (N : ℕ) (f g : (Fin N → Bool) → ℝ),
      expect (fun x => f x + g x) = expect f + expect g) := by
  sorry

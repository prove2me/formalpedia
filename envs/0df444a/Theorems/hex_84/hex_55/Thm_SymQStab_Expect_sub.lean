-- Prove2me | Theorems.hex_84.hex_55.Thm_SymQStab_Expect_sub
-- name    : SymQStab.Expect.sub
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:06.931848+00:00
-- url     : https://prove2.me/theorems/845551a7-1a03-568f-aad1-77fc8560ab60
-- title:
--   The uniform average expect respects differences
-- statement:
--   ## The uniform average respects differences
--
--   **Toolkit lemma.** For every $f, g$ on the cube,
--
--   $$\mathbb{E}[f - g] = \mathbb{E}[f] - \mathbb{E}[g].$$
--
--   The difference form is the one used by the stability *deficits* (a value minus a bound), so it is the form actually needed when a card manipulates $\Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|)$. The upstream donor is `YuQ9.Bridge.expect_sub` (`YuQ9/Bridge/Defs.lean:122`), which upstream derives from additivity and homogeneity; here it is stated directly.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Expect.sub :
    (∀ (N : ℕ) (f g : (Fin N → Bool) → ℝ),
      expect (fun x => f x - g x) = expect f - expect g) := by
  sorry

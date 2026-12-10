-- Prove2me | Theorems.hex_6a.hex_94.Thm_SymQStab_Expect_cubeNegate
-- name    : SymQStab.Expect.cubeNegate
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:14.306867+00:00
-- url     : https://prove2.me/theorems/6a942a66-cbc8-5ea9-8895-24fc7c130280
-- title:
--   The antipodal map preserves the uniform average
-- statement:
--   ## The antipodal map preserves the average
--
--   **Toolkit lemma.** The map $x \mapsto -x$ (coordinatewise negation) is an involution of the cube, hence a permutation of it, so the uniform average is invariant under it:
--
--   $$\mathbb{E}\!\left[g(-x)\right] = \mathbb{E}[g].$$
--
--   This is the measure-preserving step of the antipodal sign reflection: the noise operator satisfies $T_{-\rho} f = T_\rho(f \circ (-))$, and $F_9$ and $D$ are even, so the whole $q = 9$ and $q = 1/2$ statements are invariant under $\rho \mapsto -\rho$. The upstream donor is `YuQ9.Reduction.SortHull.noiseOp_neg_rho_eq_tilde` (`YuQ9/Reduction/SortHull.lean:72`), which states the kernel-level half of the same fact.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Expect.cubeNegate :
    (∀ (N : ℕ) (g : (Fin N → Bool) → ℝ),
      expect (fun x => g (fun i => !x i)) = expect g) := by
  sorry

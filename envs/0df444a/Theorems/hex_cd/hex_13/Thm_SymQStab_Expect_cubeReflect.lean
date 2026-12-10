-- Prove2me | Theorems.hex_cd.hex_13.Thm_SymQStab_Expect_cubeReflect
-- name    : SymQStab.Expect.cubeReflect
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T05:42:02.091925+00:00
-- url     : https://prove2.me/theorems/cd13d7a8-0a13-55c3-b414-7d1946fdec71
-- title:
--   Flipping a fixed set of coordinates preserves the uniform average
-- statement:
--   ## Flipping a fixed set of coordinates preserves the average
--
--   **Toolkit lemma.** The map $x \mapsto x \mathbin{\mathrm{xor}} m$ is an involution of the cube, hence a permutation of it, and the uniform average is invariant under permutations. So for any mask $m$ and any $g$ on the cube,
--
--   $$\mathbb{E}\!\left[g(x \mathbin{\mathrm{xor}} m)\right] = \mathbb{E}[g].$$
--
--   This is the measure-preserving step behind the sign-reflection arguments of Section 4.1 and Section 4.7: it is what lets the correlation $\rho$ be replaced by $|\rho|$ (card `SymQStab.Nine.absRhoSymmetry`) and what makes the antipodal substitution $f(x) \mapsto f(-x)$ legitimate (card `SymQStab.Nine.signReflection`). Upstream the same permutation is used in `YuQ9.Bridge.expect_noiseOp_abs_rho` (`YuQ9/Bridge/Defs.lean:156`) and `YuQ9.Reduction.SortHull.noiseOp_neg_rho_eq_tilde` (`YuQ9/Reduction/SortHull.lean:72`).
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Expect.cubeReflect :
    (∀ (N : ℕ) (m : Fin N → Bool) (g : (Fin N → Bool) → ℝ),
      expect (fun x => g (fun i => Bool.xor (x i) (m i))) = expect g) := by
  sorry

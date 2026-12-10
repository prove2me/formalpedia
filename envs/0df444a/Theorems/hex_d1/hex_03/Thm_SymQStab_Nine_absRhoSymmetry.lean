-- Prove2me | Theorems.hex_d1.hex_03.Thm_SymQStab_Nine_absRhoSymmetry
-- name    : SymQStab.Nine.absRhoSymmetry
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:33:40.16588+00:00
-- url     : https://prove2.me/theorems/d1034ae8-e056-5a3c-9492-0f4b15b4a843
-- title:
--   Sign reflection: the q = 9 potential average at rho equals the one at |rho|
-- statement:
--   ## Sign reflection of the correlation
--
--   **Mechanism lemma.** For every $f$ and every real $\rho$, the uniform average of the $q = 9$ potential along the noise operator at correlation $\rho$ is the same as along the noise operator at correlation $|\rho|$.
--
--   The mechanism is the coordinate reflection $x \mapsto \bar x$ of the cube, which carries the kernel at $\rho$ to the kernel at $-\rho$ and preserves the uniform measure. Upstream this is the family of lemmas `YuQ9.Reduction.SortHull.expect_noiseOp_abs_rho` and `noiseOp_neg_rho_eq_tilde`; the platform cards `SymQStab.Nine.signReflection` and `SymQStab.Half.signReflection` state the corresponding implication for the two potentials.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.absRhoSymmetry :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      expect (fun x => Sq 9 (noiseOp ρ f x)) = expect (fun x => Sq 9 (noiseOp |ρ| f x)) := by
  sorry

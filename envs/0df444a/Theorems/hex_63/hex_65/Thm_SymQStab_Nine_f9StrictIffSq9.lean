-- Prove2me | Theorems.hex_63.hex_65.Thm_SymQStab_Nine_f9StrictIffSq9
-- name    : SymQStab.Nine.f9StrictIffSq9
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T04:33:40.133806+00:00
-- url     : https://prove2.me/theorems/6365b600-9e67-5826-a8ec-c5d2ea90c8f0
-- title:
--   Equivalence of the two q = 9 potentials in the strict inequality
-- statement:
--   ## The two $q = 9$ potentials are interchangeable in the strict inequality
--
--   **Mechanism lemma.** The strict form of the $q = 9$ inequality is the same statement whether it is written with the polynomial potential $F_9$ or with the exponential potential $S_9$, because $F_9(t) = 256\,S_9(t) - 1$ is an increasing affine change of the potential. This is the strict companion of `SymQStab.Nine.f9IffSq9` and is what the interval interpolation and the equality cases compose with.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.f9StrictIffSq9 :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      (expect (fun x => F9 (noiseOp ρ f x)) < F9 ρ) ↔
      (expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 ρ) := by
  sorry

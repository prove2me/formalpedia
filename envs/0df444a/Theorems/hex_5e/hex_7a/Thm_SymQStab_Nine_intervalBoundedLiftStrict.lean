-- Prove2me | Theorems.hex_5e.hex_7a.Thm_SymQStab_Nine_intervalBoundedLiftStrict
-- name    : SymQStab.Nine.intervalBoundedLiftStrict
-- status  : Disproved
-- author  : @pageman
-- created : 2026-12-10T04:27:04.377614+00:00
-- url     : https://prove2.me/theorems/5e7aac04-fc1d-5bae-9383-6abb58213d8d
-- title:
--   The strict convex-hull lift of the symmetric q-stability inequality, with the dictator-only equality case
-- statement:
--   ## The strict convex-hull lift of the interval inequality, with the equality cases
--
--   **Mechanism lemma.** Fix an exponent $q > 1$ and assume $S_q$ is strictly convex on $[-1,1]$. If the strict symmetric $q$-stability inequality holds for every balanced Boolean non-dictator, then:
--
--   1. every balanced **bounded** function satisfies it strictly;
--   2. for $0 < |\rho| < 1$, equality for a balanced bounded function holds **if and only if** the function is a dictator or an anti-dictator.
--
--   The upstream donor is `YuQ9.Reduction.SortHull.even_strictConvex_bounded_and_eq` (strict variant) and `hull_convex_strict`.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.intervalBoundedLiftStrict :
    ∀ (q : ℝ), 1 < q → StrictConvexOn ℝ (Set.Icc (-1) 1) (Sq q) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) →
    ((∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) ∧
     (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f))) := by
  sorry

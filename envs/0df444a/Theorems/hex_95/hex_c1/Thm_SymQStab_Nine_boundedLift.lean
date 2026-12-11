-- Prove2me | Theorems.hex_95.hex_c1.Thm_SymQStab_Nine_boundedLift
-- name    : SymQStab.Nine.boundedLift
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:58.459041+00:00
-- url     : https://prove2.me/theorems/95c13ff5-013b-5b28-8b21-e2dd266c7d12
-- title:
--   Convex-hull lifting of the q = 9 inequality from Boolean to bounded functions
-- statement:
--   ## The convex-hull lifting at $q = 9$ (Section 4.7)
--
--   If the symmetric $9$-stability inequality holds for every balanced **Boolean** function then it holds for every balanced **bounded** function $f : \{-1,1\}^n \to [-1,1]$.
--
--   Here $F_9$ is a polynomial of even degree, so the relevant extremality argument is the convex one: splitting a non-Boolean balanced bounded function at a pair of fractional vertices lifts the Boolean inequality, strictly so whenever $\rho \ne 0$.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Nine.boundedLift :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) := by
  sorry

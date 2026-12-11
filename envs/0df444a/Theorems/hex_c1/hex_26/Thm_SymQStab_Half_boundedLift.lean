-- Prove2me | Theorems.hex_c1.hex_26.Thm_SymQStab_Half_boundedLift
-- name    : SymQStab.Half.boundedLift
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:55.37948+00:00
-- url     : https://prove2.me/theorems/c1269f04-2a44-58fc-b540-dd40f137bce3
-- title:
--   Convex-hull lifting of the half-order inequality from Boolean to bounded functions
-- statement:
--   ## The convex-hull lifting (Section 4.1, Lemma 4.3)
--
--   If the half-order inequality $\Delta_\rho(f) \ge 0$ holds for every balanced **Boolean** $f$, then it holds for every balanced **bounded** $f : \{-1,1\}^n \to [-1,1]$.
--
--   The mechanism is extremality: $D$ is strictly concave and $T_\rho$ is injective for $\rho \ne 0$, so splitting a non-Boolean balanced bounded function at a pair of fractional vertices lifts the Boolean inequality to it, and strictly so whenever $\rho \ne 0$. This is the step that turns a Boolean theorem into a bounded one, and it is used at both endpoints.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.boundedLift :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 0 ≤ deficit ρ f) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → |ρ| ≤ 1 → 0 ≤ deficit ρ f) := by
  sorry

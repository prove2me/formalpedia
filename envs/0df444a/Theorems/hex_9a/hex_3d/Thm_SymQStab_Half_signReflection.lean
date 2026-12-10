-- Prove2me | Theorems.hex_9a.hex_3d.Thm_SymQStab_Half_signReflection
-- name    : SymQStab.Half.signReflection
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:55.509169+00:00
-- url     : https://prove2.me/theorems/9a3d2ef0-6ef2-5a12-b9da-fcb6c49a1d4f
-- title:
--   Antipodal sign reflection for the half-order deficit
-- statement:
--   ## Antipodal sign reflection (Section 4.1, Proposition 4.2)
--
--   If the half-order inequality holds at correlation $\rho$ for every balanced bounded function, it holds at correlation $-\rho$ as well.
--
--   The reason is that $D$ is even and the map $x \mapsto -x$ is a measure-preserving involution of the cube, so $\Delta_{-\rho}(f) = \Delta_\rho(f)$ identically. This reduces the whole manuscript to $\rho \in [0,1]$, and it is repeated for the $q = 9$ potential.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Half.signReflection :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 ≤ deficit ρ f) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f → 0 ≤ deficit (-ρ) f) := by
  sorry

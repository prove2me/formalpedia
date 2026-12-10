-- Prove2me | Theorems.hex_99.hex_d4.Thm_SymQStab_Kernel_D_ge_one
-- name    : SymQStab.Kernel.D_ge_one
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:54.942062+00:00
-- url     : https://prove2.me/theorems/99d461a8-6e13-5df6-9e4e-a58e84c162db
-- title:
--   The half-order functional D is at least 1, with equality exactly at |t| = 1
-- statement:
--   ## The half-order functional is at least one
--
--   D(t) = sqrt(1 + sqrt(1 - t^2)) is at least 1 for every real t, with equality exactly at |t| = 1. The inequality is trivial since 1 - t^2 is non-negative makes the inner square root non-negative; the equality case is what makes the endpoint regime |rho| = 1 sharp, because it says the deficit vanishes exactly when the function is Boolean.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.D_ge_one :
    ∀ t : ℝ, 1 ≤ D t := by
  sorry

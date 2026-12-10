-- Prove2me | Theorems.hex_d2.hex_9d.Thm_SymQStab_Kernel_noiseOpZero
-- name    : SymQStab.Kernel.noiseOpZero
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:24:48.356399+00:00
-- url     : https://prove2.me/theorems/d29dacf1-2adb-5a5f-b489-6cc34ccdb3eb
-- title:
--   The noise operator at rho = 0 is the averaging operator
-- statement:
--   ## The noise operator at rho = 0 is the averaging operator
--
--   T_0 f at x equals 2^{-N} times the sum of f over the cube, that is the constant E[f]. For a balanced function this is 0.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.noiseOpZero :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool),
      noiseOp (N := N) 0 f x = (1 / 2 : ℝ) ^ N * ∑ y, f y) := by
  sorry

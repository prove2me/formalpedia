-- Prove2me | Theorems.hex_91.hex_50.Thm_SymQStab_Kernel_kernelAntipode
-- name    : SymQStab.Kernel.kernelAntipode
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-10T00:32:23.641781+00:00
-- url     : https://prove2.me/theorems/9150040d-2ac7-5688-8d65-cdfdd3c42d50
-- title:
--   The Bonami-Beckner kernel at rho = -1 is the antipodal point mass
-- statement:
--   ## The noise kernel at rho = -1 is the antipodal point mass
--
--   At the minimal correlation the kernel is 1 exactly on the antipode of x and 0 everywhere else: the factor at coordinate i is 1 when x and y disagree there and 0 when they agree, so the product is 1 exactly when y is the antipode of x.
--
--   Note the asymmetry with rho = +1: there the kernel is 1 exactly on the diagonal, because there the factor is 1 when x and y agree. Together with the evenness of the functionals this is what makes the sign reflection Delta_{-rho}(f) = Delta_rho(f) work.
-- source:
--   https://arxiv.org/abs/2612.11578

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem SymQStab.Kernel.kernelAntipode :
    (∀ (N : ℕ) (x y : Fin N → Bool),
      noiseKernel (N := N) (-1) x y = if y = (fun i => !(x i)) then 1 else 0) := by
  sorry

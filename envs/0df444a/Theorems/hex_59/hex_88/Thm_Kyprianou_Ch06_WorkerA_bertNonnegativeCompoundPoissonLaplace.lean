-- Prove2me | Theorems.hex_59.hex_88.Thm_Kyprianou_Ch06_WorkerA_bertNonnegativeCompoundPoissonLaplace
-- name    : Kyprianou.Ch06.WorkerA.bertNonnegativeCompoundPoissonLaplace
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T11:42:59.389618+00:00
-- url     : https://prove2.me/theorems/59881c22-e824-5bb6-9c2a-9d3831dd2f0b
-- title:
--   Nonnegative compound Poisson support and Laplace transform
-- statement:
--   The finite compound Poisson distribution with nonnegative marks is supported on the nonnegative half-line and its nonnegative Laplace transform is the exponential of the intensity times the mark Laplace transform minus one.
-- source:
--   Maller (2018), specialised lower and upper probability estimates.

import Definitions.hex_5d.hex_5e.Def_KSATSingleFlip_Connect_SoftField
import Mathlib.Probability.Independence.Integration
import Mathlib.Data.ENNReal.BigOperators
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertNonnegativeCompoundPoissonLaplace (F : Measure Real) [IsProbabilityMeasure F]
    (hF : ∀ᵐ x ∂F, 0 ≤ x) (r : NNReal) (s : Real) (hs : 0 ≤ s) :
    let C := KSATSingleFlip.Connect.compoundPoisson ((r : ENNReal) • F)
    (∀ᵐ y ∂C, 0 ≤ y) ∧
    (∫⁻ y, ENNReal.ofReal (Real.exp (-s*y)) ∂C) =
      ENNReal.ofReal (Real.exp ((r : Real) *
        ((∫⁻ x, ENNReal.ofReal (Real.exp (-s*x)) ∂F).toReal - 1))) := by
  sorry

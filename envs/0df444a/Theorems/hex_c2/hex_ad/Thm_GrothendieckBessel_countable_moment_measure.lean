-- Prove2me | Theorems.hex_c2.hex_ad.Thm_GrothendieckBessel_countable_moment_measure
-- name    : GrothendieckBessel.countable_moment_measure
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:44:00.07819+00:00
-- url     : https://prove2.me/theorems/c2adb950-0c43-5c94-99b0-64ea10c1aa41
-- title:
--   Grothendieck Bessel: countable moment measure
-- statement:
--   Countable moment measure obtained from finite satisfiability and compactness.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L392-L402
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L392-L402

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel

theorem GrothendieckBessel.countable_moment_measure
    {J : Type*} [Countable J]
    (h : J → J → ℂ)
    (hh : FiniteHermitianPositiveContraction h) :
    ∃ μ : ProbabilityMeasure (ClosedComplexUnitDiskProduct J),
      ∀ j k,
        ∫ x, diskMomentBCF j k x ∂(μ : Measure (ClosedComplexUnitDiskProduct J)) =
          h j k := by sorry

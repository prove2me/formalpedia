-- Prove2me | Theorems.hex_d7.hex_7d.Thm_GrothendieckBessel_momentIntegral_continuous
-- name    : GrothendieckBessel.momentIntegral_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:38.481343+00:00
-- url     : https://prove2.me/theorems/d77dcc46-7aed-524b-8bdb-0abc8e23093c
-- title:
--   Grothendieck Bessel: moment Integral continuous
-- statement:
--   The map sending a probability measure to its `(j,k)` moment is continuous.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L87-L91
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L87-L91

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

theorem GrothendieckBessel.momentIntegral_continuous
    {J : Type*} [Countable J] (j k : J) :
    Continuous fun μ : ProbabilityMeasure (ClosedComplexUnitDiskProduct J) =>
      ∫ x, diskMomentBCF j k x ∂(μ : Measure (ClosedComplexUnitDiskProduct J)) := by sorry

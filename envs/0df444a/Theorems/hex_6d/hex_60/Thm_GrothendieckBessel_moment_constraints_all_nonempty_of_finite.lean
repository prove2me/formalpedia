-- Prove2me | Theorems.hex_6d.hex_60.Thm_GrothendieckBessel_moment_constraints_all_nonempty_of_finite
-- name    : GrothendieckBessel.moment_constraints_all_nonempty_of_finite
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:43:59.895133+00:00
-- url     : https://prove2.me/theorems/6d6045a0-62bc-522f-b5e7-a5453674e9b8
-- title:
--   Grothendieck Bessel: moment constraints all nonempty of finite
-- statement:
--   Finite intersection property in the compact space of disk-product probability measures.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L351-L361
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L351-L361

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

theorem GrothendieckBessel.moment_constraints_all_nonempty_of_finite
    {J : Type*} [Countable J]
    (h : J → J → ℂ)
    (hfinite : ∀ S : Finset (J × J),
      (⋂ p ∈ S, momentConstraint h p.1 p.2).Nonempty) :
    (⋂ p : J × J, momentConstraint h p.1 p.2).Nonempty := by sorry

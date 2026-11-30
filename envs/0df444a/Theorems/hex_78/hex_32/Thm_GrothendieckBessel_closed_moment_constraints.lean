-- Prove2me | Theorems.hex_78.hex_32.Thm_GrothendieckBessel_closed_moment_constraints
-- name    : GrothendieckBessel.closed_moment_constraints
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:41.890221+00:00
-- url     : https://prove2.me/theorems/783204c2-1c93-51a9-8593-adaab98d63cf
-- title:
--   Grothendieck Bessel: closed moment constraints
-- statement:
--   Closedness of one moment constraint.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L101-L105
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L101-L105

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

theorem GrothendieckBessel.closed_moment_constraints
    {J : Type*} [Countable J]
    (h : J → J → ℂ) (j k : J) :
    IsClosed (momentConstraint h j k) := by sorry

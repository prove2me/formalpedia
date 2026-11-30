-- Prove2me | Theorems.hex_7b.hex_69.Thm_GrothendieckBessel_FiniteHermitianPositiveContraction_restrictSubtype
-- name    : GrothendieckBessel.FiniteHermitianPositiveContraction.restrictSubtype
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:58.489245+00:00
-- url     : https://prove2.me/theorems/7b694060-2619-5f7d-8e04-7c20a5587365
-- title:
--   Finite Hermitian Positive Contraction: restrict Subtype
-- statement:
--   Restriction of a positive-contraction kernel to a finite subtype. This is the
--   adapter needed before applying the finite Olevskii black box to finitely many
--   coordinates of a countable kernel.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L112-L147
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L112-L147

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

theorem GrothendieckBessel.FiniteHermitianPositiveContraction.restrictSubtype
    {J : Type*} {h : J → J → ℂ}
    (hh : FiniteHermitianPositiveContraction h) (S : Finset J) :
    FiniteHermitianPositiveContraction
      (fun a b : {j // j ∈ S} => h a b) := by sorry

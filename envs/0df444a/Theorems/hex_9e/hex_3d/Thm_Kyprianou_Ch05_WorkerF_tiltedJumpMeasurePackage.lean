-- Prove2me | Theorems.hex_9e.hex_3d.Thm_Kyprianou_Ch05_WorkerF_tiltedJumpMeasurePackage
-- name    : Kyprianou.Ch05.WorkerF.tiltedJumpMeasurePackage
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:48:56.803305+00:00
-- url     : https://prove2.me/theorems/9e3dc684-3218-46bc-a32a-a469525d817c
-- title:
--   tiltedJumpMeasurePackage
-- statement:
--   Construct the finite positive jump kernel with Lebesgue density. Evaluate its total mass, positive tails and Laplace transforms by the tilted integral identities, preserving nonnegative support and absence of atoms.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.tiltedJumpMeasurePackage
    (Pi : Measure ℝ) (a : ℝ) (ha : 0 < a)
    (hmin : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (hi : IntegrableOn (fun z : ℝ => Real.exp (a*z)-1) (Ioi 0) Pi) :
    ∃ K : Measure ℝ,
      IsFiniteMeasure K ∧ K (Iio 0) = 0 ∧ (∀ u : ℝ, K {u} = 0) ∧
      K univ = ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (a*z)-1 ∂Pi) ∧
      (∀ u : ℝ, 0 ≤ u →
        K (Ioi u) = ENNReal.ofReal (Real.exp (-a*u) *
          (∫ z in Ioi u, Real.exp (a*z)-Real.exp (a*u) ∂Pi))) ∧
      (∀ b : ℝ, 0 ≤ b →
        (∫⁻ v, ENNReal.ofReal (Real.exp (-b*v)) ∂K) =
          ENNReal.ofReal (a/(a+b)) *
            (ENNReal.ofReal (∫ z in Ioi (0 : ℝ), Real.exp (a*z)-1 ∂Pi) +
             ENNReal.ofReal (∫ z in Ioi (0 : ℝ), 1-Real.exp (-b*z) ∂Pi))) := by
  sorry

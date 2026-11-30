-- Prove2me | Theorems.hex_49.hex_b4.Thm_Kyprianou_Ch05_WorkerG_defectiveCrossingCellMass
-- name    : Kyprianou.Ch05.WorkerG.defectiveCrossingCellMass
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:28.704886+00:00
-- url     : https://prove2.me/theorems/49b4c066-cde1-5b89-b8f0-654544f1c14a
-- title:
--   Defective crossing cell mass
-- statement:
--   On a live record, the restricted pair law controls the crossing cell.
-- source:
--   Kyprianou (2006), Exercise 5.2; source-bound defective ladder-record renewal proof

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectiveCrossingCellMass
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Measure ℝ) [SFinite F] (r : ENNReal)
    (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hLaw : ∀ n, (P.restrict (D n)).map (fun w => (S n w, J n w)) =
      (r^(n+1) • renewalConvolutionPower F n).prod F)
    (x : ℝ) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApos : A ⊆ Ioi 0) (n : ℕ) :
    P ({w | S n w ∈ Icc 0 x ∧ J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n) =
      r^(n+1) * renewalJointKernel (renewalConvolutionPower F n) F x A B := by sorry

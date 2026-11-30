-- Prove2me | Theorems.hex_72.hex_db.Thm_Kyprianou_Ch05_WorkerG_defectiveRecordKernelFromLiveCells
-- name    : Kyprianou.Ch05.WorkerG.defectiveRecordKernelFromLiveCells
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:28.714897+00:00
-- url     : https://prove2.me/theorems/72db68ce-5610-5eba-b3c1-760c52964373
-- title:
--   Defective record kernel from live cells
-- statement:
--   A physical record decomposition transfers to the defective joint kernel once the live restricted record laws and disjoint crossing cells are proved. All physical hypotheses are explicit; no renewal equality is assumed.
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

theorem Kyprianou.Ch05.WorkerG.defectiveRecordKernelFromLiveCells
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Measure ℝ) [SFinite F] (r : ENNReal)
    (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hmD : ∀ n, MeasurableSet (D n))
    (hLaw : ∀ n, (P.restrict (D n)).map (fun w => (S n w, J n w)) =
      (r^(n+1) • renewalConvolutionPower F n).prod F)
    (x : ℝ) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hApos : A ⊆ Ioi 0)
    (E : Set Ω)
    (hUnion : E =ᵐ[P] ⋃ n : ℕ, ({w | S n w ∈ Icc 0 x ∧
      J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n))
    (hDisj : Pairwise (AEDisjoint P on (fun n : ℕ => ({w | S n w ∈ Icc 0 x ∧
      J n w-(x-S n w) ∈ A ∧ x-S n w ∈ B} ∩ D n)))) :
    P E = r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by sorry

-- Prove2me | Theorems.hex_69.hex_21.Thm_Kyprianou_Ch05_WorkerG_defectivePathStateLaws
-- name    : Kyprianou.Ch05.WorkerG.defectivePathStateLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:31.273619+00:00
-- url     : https://prove2.me/theorems/6921e419-cd08-53da-b845-872265988c82
-- title:
--   Defective path state laws
-- statement:
--   The restricted joint law of the accumulated height and fresh path propagates by induction; no repeated stopping-time construction is needed.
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
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectivePathStateLaws
    {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure E) [IsProbabilityMeasure μ]
    (F : Measure ℝ) [IsProbabilityMeasure F] (r : ENNReal) (hr : r < 1)
    (C : Set E) (hC : MeasurableSet C) (j : E → ℝ) (R : E → E)
    (hj : Measurable j) (hR : Measurable R)
    (hFresh : (μ.restrict C).map (fun z => (j z,R z)) = (r • F).prod μ)
    (S : ℕ → Ω → ℝ) (Z : ℕ → Ω → E) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmZ : ∀ n, Measurable (Z n))
    (hS0 : S 0 = fun _ => 0) (hZ0 : P.map (Z 0) = μ) (hD0 : D 0 = univ)
    (hS : ∀ n, S (n+1) = fun w => S n w + j (Z n w))
    (hZ : ∀ n, Z (n+1) = R ∘ Z n)
    (hD : ∀ n, D (n+1) = D n ∩ (Z n) ⁻¹' C) :
    (∀ n, (P.restrict (D n)).map (fun w => (S n w,Z n w)) =
      (r^n • renewalConvolutionPower F n).prod μ) ∧
    (∀ n, (P.restrict (D (n+1))).map (fun w => (S n w,j (Z n w))) =
      (r^(n+1) • renewalConvolutionPower F n).prod F) := by sorry

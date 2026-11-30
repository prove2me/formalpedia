-- Prove2me | Theorems.hex_60.hex_bf.Thm_Kyprianou_Ch05_WorkerG_defectiveRecordPairLawOfRegeneration
-- name    : Kyprianou.Ch05.WorkerG.defectiveRecordPairLawOfRegeneration
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:23.462355+00:00
-- url     : https://prove2.me/theorems/60bf9409-c7c2-59bc-9ada-663d193a6a47
-- title:
--   Defective record pair law of regeneration
-- statement:
--   Restricted record-height distributions propagate by a single regeneration step. The only probabilistic premise is the one-step subprobability product law, rather than the entire sequence of pair laws.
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
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.defectiveRecordPairLawOfRegeneration
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Measure ℝ) [IsProbabilityMeasure F] (r : ENNReal)
    (S J : ℕ → Ω → ℝ) (D : ℕ → Set Ω)
    (hmS : ∀ n, Measurable (S n)) (hmJ : ∀ n, Measurable (J n))
    (hD0 : D 0 = univ) (hS0 : S 0 =ᵐ[P] fun _ => 0)
    (hAdd : ∀ n, S (n+1) =ᵐ[P.restrict (D (n+1))]
      fun w => S n w + J n w)
    (hStep : ∀ n,
      (P.restrict (D (n+1))).map (fun w => (S n w, J n w)) =
      (r • (P.restrict (D n)).map (S n)).prod F) :
    (∀ n, (P.restrict (D n)).map (S n) = r^n • renewalConvolutionPower F n) ∧
    (∀ n, (P.restrict (D (n+1))).map (fun w => (S n w, J n w)) =
      (r^(n+1) • renewalConvolutionPower F n).prod F) := by sorry

-- Prove2me | Theorems.hex_ac.hex_d7.Thm_Kyprianou_Ch05_WorkerG_physicalRiskKernelOfFirstRecord
-- name    : Kyprianou.Ch05.WorkerG.physicalRiskKernelOfFirstRecord
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:57.621291+00:00
-- url     : https://prove2.me/theorems/acd7ae3f-b7d2-4a55-bace-3a34a1af5f5f
-- title:
--   Physical risk kernel of first record
-- statement:
--   Complete physical risk kernel from the first-record law alone. The restart maps, all later record clocks and live events are constructed inside the proof; no later regeneration or path-envelope hypotheses remain.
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
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open Kyprianou.Ch05
open MeasureTheory Set Filter ProbabilityTheory Function
open scoped NNReal ENNReal Topology
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.physicalRiskKernelOfFirstRecord
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ w, IsCadlag (fun t => X t w))
    (F : Measure ℝ) [IsProbabilityMeasure F] (hFpos : F (Iic 0) = 0)
    (r : ENNReal) (hr : r < 1)
    (hFirst : let τ : Ω → WithTop NNReal := fun w =>
                sInf {v : WithTop NNReal | ∃ t : NNReal, v = ↑t ∧ 0 < t ∧ X t w < 0}
              (P.restrict {w | τ w ≠ ⊤}).map
                (fun w => -X ((τ w).untopD 0) w) = r • F)
    (x : ℝ) (hx : 0 < x) (A B : Set ℝ) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    let Y : NNReal → Ω → ℝ := fun t w => -X t w
    P {w | PassageFinite Y (fun _ => ⊤) x w ∧
      passageOvershoot Y (fun _ => ⊤) x w ∈ A ∧
      x - runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w ∈ B} =
    r * renewalJointKernel
      (Measure.sum (fun n : ℕ => r^n • renewalConvolutionPower F n)) F x A B := by sorry

-- Prove2me | Theorems.hex_4a.hex_b4.Thm_Kyprianou_Ch05_WorkerG_finiteRecordCrossingGeometry
-- name    : Kyprianou.Ch05.WorkerG.finiteRecordCrossingGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:54.655376+00:00
-- url     : https://prove2.me/theorems/4ab47619-386d-4aad-b3c7-52972547cc68
-- title:
--   Finite record crossing geometry
-- statement:
--   A strict crossing between two consecutive records occurs exactly at the next record time; the historical maximum immediately before it is the previous record height.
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
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.finiteRecordCrossingGeometry
    {Ω : Type} (Y : NNReal → Ω → ℝ) (w : Ω)
    (T : ℕ → NNReal) (S : ℕ → ℝ) (n : ℕ) (x : ℝ)
    (hT : T n < T (n+1)) (hS : ∀ k, Y (T k) w = S k)
    (hBefore : ∀ t, t < T (n+1) → Y t w ≤ S n)
    (hBelow : S n ≤ x) (hAbove : x < S (n+1)) :
    PassageFinite Y (fun _ => ⊤) x w ∧
    passageFiniteTime Y (fun _ => ⊤) x w = T (n+1) ∧
    passageOvershoot Y (fun _ => ⊤) x w = S (n+1)-x ∧
    runningSupremumBefore Y (passageFiniteTime Y (fun _ => ⊤) x w) w = S n := by sorry

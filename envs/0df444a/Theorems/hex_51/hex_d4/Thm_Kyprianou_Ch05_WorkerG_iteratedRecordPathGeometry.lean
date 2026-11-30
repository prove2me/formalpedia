-- Prove2me | Theorems.hex_51.hex_d4.Thm_Kyprianou_Ch05_WorkerG_iteratedRecordPathGeometry
-- name    : Kyprianou.Ch05.WorkerG.iteratedRecordPathGeometry
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:31.932777+00:00
-- url     : https://prove2.me/theorems/51d404d0-d9bb-52c9-ae72-5b1c3beb70c6
-- title:
--   Iterated record path geometry
-- statement:
--   Deterministic geometry of iterated measurable restart paths. The physical clock advances by the finite representative of the local strict passage, and remains fixed when there is no further record.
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

theorem Kyprianou.Ch05.WorkerG.iteratedRecordPathGeometry
    (X : NNReal → ℝ) (h0 : X 0 = 0)
    (hc : ∀ t, ContinuousWithinAt X (Ici t) t)
    (c : (NNReal → ℝ) → WithTop NNReal)
    (j : (NNReal → ℝ) → ℝ) (R : (NNReal → ℝ) → (NNReal → ℝ))
    (hMaps : ∀ z : NNReal → ℝ, z 0 = 0 →
      (∀ t, ContinuousWithinAt z (Ici t) t) →
      c z = sInf {v : WithTop NNReal | ∃ t : NNReal,
        v = ↑t ∧ 0 < t ∧ z t < 0} ∧
      j z = -z ((c z).untopD 0) ∧
      R z = fun u => z ((c z).untopD 0+u)-z ((c z).untopD 0))
    (T : ℕ → NNReal) (S : ℕ → ℝ) (Z : ℕ → NNReal → ℝ)
    (hT0 : T 0 = 0) (hS0 : S 0 = 0) (hZ0 : Z 0 = X)
    (hT : ∀ n, T (n+1) = T n + (c (Z n)).untopD 0)
    (hS : ∀ n, S (n+1) = S n + j (Z n))
    (hZ : ∀ n, Z (n+1) = R (Z n)) :
    (∀ n, Z n = fun u => X (T n+u)-X (T n)) ∧
    (∀ n, S n = -X (T n)) ∧
    Monotone S ∧
    (∀ n, ∀ t, t < T (n+1) → -X t ≤ S n) ∧
    (∀ n, c (Z n) = ⊤ → ∀ t, -X t ≤ S n) ∧
    (∀ n, 0 < j (Z n) → T n < T (n+1)) := by sorry

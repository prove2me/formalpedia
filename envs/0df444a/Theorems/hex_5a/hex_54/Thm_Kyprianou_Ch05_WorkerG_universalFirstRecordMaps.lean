-- Prove2me | Theorems.hex_5a.hex_54.Thm_Kyprianou_Ch05_WorkerG_universalFirstRecordMaps
-- name    : Kyprianou.Ch05.WorkerG.universalFirstRecordMaps
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:28.639056+00:00
-- url     : https://prove2.me/theorems/5a54d8b4-4e02-55e7-a9f5-f0a84b4417ee
-- title:
--   Universal first record maps
-- statement:
--   A measurable first-record clock, mark and restart map on the full coordinate path space. Agreement is required only on right-continuous paths beginning at zero.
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

theorem Kyprianou.Ch05.WorkerG.universalFirstRecordMaps :
    ∃ c : (NNReal → ℝ) → WithTop NNReal,
    ∃ j : (NNReal → ℝ) → ℝ,
    ∃ R : (NNReal → ℝ) → (NNReal → ℝ),
      Measurable c ∧ Measurable j ∧ Measurable R ∧
      ∀ z : NNReal → ℝ, z 0 = 0 →
        (∀ t, ContinuousWithinAt z (Ici t) t) →
        c z = sInf {v : WithTop NNReal | ∃ t : NNReal,
          v = ↑t ∧ 0 < t ∧ z t < 0} ∧
        j z = -z ((c z).untopD 0) ∧
        R z = fun u => z ((c z).untopD 0+u)-z ((c z).untopD 0) := by sorry

-- Prove2me | Theorems.hex_a7.hex_f2.Thm_Kyprianou_Ch05_WorkerG_universalFirstRecordProduct
-- name    : Kyprianou.Ch05.WorkerG.universalFirstRecordProduct
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:35.682728+00:00
-- url     : https://prove2.me/theorems/a7f2d5a6-03e7-517b-8c42-3918fc7abda4
-- title:
--   Universal first record product
-- statement:
--   The one-record product law transfers from the physical process to universal measurable path maps. This is the sole probabilistic renewal input needed for iteration on path space.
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
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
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

theorem Kyprianou.Ch05.WorkerG.universalFirstRecordProduct
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ t, Measurable (X t)) (hc : ∀ w, IsCadlag (fun t => X t w))
    (F : Measure ℝ) (r : ENNReal)
    (c : (NNReal → ℝ) → WithTop NNReal)
    (j : (NNReal → ℝ) → ℝ) (R : (NNReal → ℝ) → (NNReal → ℝ))
    (hcm : Measurable c) (hjm : Measurable j) (hRm : Measurable R)
    (hMaps : ∀ z : NNReal → ℝ, z 0 = 0 →
      (∀ t, ContinuousWithinAt z (Ici t) t) →
      c z = sInf {v : WithTop NNReal | ∃ t : NNReal,
        v = ↑t ∧ 0 < t ∧ z t < 0} ∧
      j z = -z ((c z).untopD 0) ∧
      R z = fun u => z ((c z).untopD 0+u)-z ((c z).untopD 0))
    (hFirst : let τ : Ω → WithTop NNReal := fun w =>
                sInf {v : WithTop NNReal | ∃ t : NNReal, v = ↑t ∧ 0 < t ∧ X t w < 0}
              (P.restrict {w | τ w ≠ ⊤}).map
                (fun w => -X ((τ w).untopD 0) w) = r • F) :
    let μ := P.map (fun w t => X t w)
    (μ.restrict {z | c z ≠ ⊤}).map (fun z => (j z,R z)) = (r • F).prod μ := by sorry

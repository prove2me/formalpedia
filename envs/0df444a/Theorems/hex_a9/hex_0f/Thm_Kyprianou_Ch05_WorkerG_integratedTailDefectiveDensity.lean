-- Prove2me | Theorems.hex_a9.hex_0f.Thm_Kyprianou_Ch05_WorkerG_integratedTailDefectiveDensity
-- name    : Kyprianou.Ch05.WorkerG.integratedTailDefectiveDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:38.125843+00:00
-- url     : https://prove2.me/theorems/a90f4175-3203-5ed3-bdaa-9d63c2ce3e04
-- title:
--   Integrated tail defective density
-- statement:
--   The reflected tail measure scaled by its mean-to-drift ratio is precisely the defective first-record mark measure.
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
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch05
attribute [local instance] Classical.propDecidable

theorem Kyprianou.Ch05.WorkerG.integratedTailDefectiveDensity
    (nu : Measure ℝ) (m d : ℝ) (hm : 0 < m) (hd : 0 < d)
    (hfin : ∀ z > 0, nu (Ioi z) ≠ ⊤) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun z => ENNReal.ofReal (1/d) * nu (Ioi z)) =
    ENNReal.ofReal (m/d) • ascendingRecordJumpDistribution nu m := by sorry

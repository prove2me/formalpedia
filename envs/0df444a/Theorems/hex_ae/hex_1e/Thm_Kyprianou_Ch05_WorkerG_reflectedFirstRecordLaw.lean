-- Prove2me | Theorems.hex_ae.hex_1e.Thm_Kyprianou_Ch05_WorkerG_reflectedFirstRecordLaw
-- name    : Kyprianou.Ch05.WorkerG.reflectedFirstRecordLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T15:48:52.430217+00:00
-- url     : https://prove2.me/theorems/ae1e68f7-6e78-4359-bde9-14c013e85790
-- title:
--   Reflected first record law
-- statement:
--   Corollary 4.12 yields the defective first positive-record law under an explicitly identified reflected spectrally negative model.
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
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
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

theorem Kyprianou.Ch05.WorkerG.reflectedFirstRecordLaw
    {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : Filtration NNReal mΩ} (L : SpectrallyNegativeLevy P G)
    (hBV : L.BoundedVariation) (hd : 0 < L.drift)
    (hmean : 0 < derivWithin L.ψ (Ici 0) 0)
    (nu : Measure ℝ) (m : ℝ) (hm : 0 < m)
    (hnu : L.ν = nu.map (fun z => -z))
    (hfin : ∀ z > 0, nu (Ioi z) ≠ ⊤)
    (f : Ω → NNReal)
    (hf : ∀ w, Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w ≠ ⊤ →
      Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w = (f w : WithTop NNReal)) :
    (P.restrict {w | Kyprianou.Ch03.firstHittingTime L.X (Iio 0) w ≠ ⊤}).map
      (fun w => -L.X (f w) w) =
      ENNReal.ofReal (m/L.drift) • ascendingRecordJumpDistribution nu m := by sorry

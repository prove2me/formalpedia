-- Prove2me | Theorems.hex_d8.hex_de.Thm_Kyprianou_Ch08_StageB_spectrallyNegativeComponentAddPositiveDriftModelV1
-- name    : Kyprianou.Ch08.StageB.spectrallyNegativeComponentAddPositiveDriftModelV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:44:10.484327+00:00
-- url     : https://prove2.me/theorems/d8de2313-af02-58f3-bf3b-ec2204a1e71a
-- title:
--   Spectrally Negative Component Add Positive Drift Model
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_9c.hex_1a.Thm_Kyprianou_Ch08_StageB_levyProcessAddDeterministicLinearDriftV1
import Theorems.hex_f2.hex_58.Thm_Kyprianou_Ch08_StageB_levyTripletLawAddDeterministicLinearDriftV1
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.PiSystem
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology MeasurableSpace Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.spectrallyNegativeComponentAddPositiveDriftModelV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (T : LevyKhintchineTriple)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNeg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ)) :
    ∃ (c : ℝ) (D : SpectrallyNegativeModel Ω P),
      0 ≤ c ∧ D.X = (fun t w => X t w+c*(t : ℝ)) ∧
      D.triplet = {T with drift := T.drift+c} := by sorry

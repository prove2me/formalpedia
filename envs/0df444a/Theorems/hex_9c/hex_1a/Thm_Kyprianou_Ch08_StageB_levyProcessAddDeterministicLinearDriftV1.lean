-- Prove2me | Theorems.hex_9c.hex_1a.Thm_Kyprianou_Ch08_StageB_levyProcessAddDeterministicLinearDriftV1
-- name    : Kyprianou.Ch08.StageB.levyProcessAddDeterministicLinearDriftV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:41:20.066105+00:00
-- url     : https://prove2.me/theorems/9c1a43a8-63f8-5784-a644-2414e23c4083
-- title:
--   Levy Process Add Deterministic Linear Drift
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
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

theorem Kyprianou.Ch08.StageB.levyProcessAddDeterministicLinearDriftV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : ProbabilityTheory.IsLevyProcess X P) (c : ℝ) :
    ProbabilityTheory.IsLevyProcess (fun t w => X t w + c*(t : ℝ)) P := by sorry

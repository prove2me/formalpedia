-- Prove2me | Theorems.hex_6e.hex_0c.Thm_Kyprianou_Ch08_StageB_negativeLevyBoundedVariationMomentEquivV1
-- name    : Kyprianou.Ch08.StageB.negativeLevyBoundedVariationMomentEquivV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:45:13.111905+00:00
-- url     : https://prove2.me/theorems/6e0c9dee-adbf-54d8-afb0-529d4e1348c6
-- title:
--   Negative Levy Bounded Variation Moment Equiv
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

theorem Kyprianou.Ch08.StageB.negativeLevyBoundedVariationMomentEquivV1 (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Ici (0 : ℝ)) = 0) :
    (∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂ν) < ⊤ ↔
      Integrable (fun z : ℝ => min (1 : ℝ) |z|) ν := by sorry

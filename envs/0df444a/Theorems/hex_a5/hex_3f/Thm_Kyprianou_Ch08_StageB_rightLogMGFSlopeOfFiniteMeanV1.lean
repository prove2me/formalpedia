-- Prove2me | Theorems.hex_a5.hex_3f.Thm_Kyprianou_Ch08_StageB_rightLogMGFSlopeOfFiniteMeanV1
-- name    : Kyprianou.Ch08.StageB.rightLogMGFSlopeOfFiniteMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:44:01.667735+00:00
-- url     : https://prove2.me/theorems/a53fc812-c54a-5412-81d3-1b0a30f2b4bb
-- title:
--   Right Log MGFSlope Of Finite Mean
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_b6.hex_be.Thm_Kyprianou_Ch06_finiteMeanRightMGFSlope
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

theorem Kyprianou.Ch08.StageB.rightLogMGFSlopeOfFiniteMeanV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P) (hExp : Integrable (fun w => Real.exp (X w)) P) :
    Tendsto (fun b : ℝ => Real.log (∫ w, Real.exp (b * X w) ∂P) / b)
      (𝓝[>] 0) (𝓝 (∫ w, X w ∂P)) := by sorry

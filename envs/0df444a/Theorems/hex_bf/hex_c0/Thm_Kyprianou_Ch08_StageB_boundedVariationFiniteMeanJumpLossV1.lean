-- Prove2me | Theorems.hex_bf.hex_c0.Thm_Kyprianou_Ch08_StageB_boundedVariationFiniteMeanJumpLossV1
-- name    : Kyprianou.Ch08.StageB.boundedVariationFiniteMeanJumpLossV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:47:51.288741+00:00
-- url     : https://prove2.me/theorems/bfc0a97c-e8bf-5452-b1c9-0e7337ffe38f
-- title:
--   Bounded Variation Finite Mean Jump Loss
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_68.hex_fa.Thm_Kyprianou_Ch08_StageB_boundedVariationTripletLaplaceJumpLossV1
import Theorems.hex_a5.hex_3f.Thm_Kyprianou_Ch08_StageB_rightLogMGFSlopeOfFiniteMeanV1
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

theorem Kyprianou.Ch08.StageB.boundedVariationFiniteMeanJumpLossV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (hX : Integrable X P)
    (a : ℝ) (ν : Measure ℝ) (hν : ProbabilityTheory.IsLevyMeasure ν)
    (hneg : ν (Ici (0 : ℝ)) = 0) (hBV : HasBoundedVariationTriplet 0 ν)
    (hMGF : ∀ b : ℝ, 0 ≤ b →
      Integrable (fun w => Real.exp (b*X w)) P ∧
      (∫ w, Real.exp (b*X w) ∂P) = Real.exp (tripletLaplace a 0 ν b)) :
    (∫⁻ z, ENNReal.ofReal (-z) ∂ν) =
      ENNReal.ofReal (bvDrift a ν - ∫ w, X w ∂P) ∧
    0 ≤ bvDrift a ν - ∫ w, X w ∂P := by sorry

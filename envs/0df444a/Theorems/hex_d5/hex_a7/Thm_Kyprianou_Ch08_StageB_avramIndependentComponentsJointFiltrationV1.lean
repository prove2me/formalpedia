-- Prove2me | Theorems.hex_d5.hex_a7.Thm_Kyprianou_Ch08_StageB_avramIndependentComponentsJointFiltrationV1
-- name    : Kyprianou.Ch08.StageB.avramIndependentComponentsJointFiltrationV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:42:40.413165+00:00
-- url     : https://prove2.me/theorems/d5a78d88-3354-5c66-9ce9-3ec5a01511c7
-- title:
--   Avram Independent Components Joint Filtration
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_46.hex_b5.Thm_Kyprianou_Ch08_StageB_independentOwnIncrementOfAllComponentPastsV1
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

theorem Kyprianou.Ch08.StageB.avramIndependentComponentsJointFiltrationV1 {Ω ι : Type} [mΩ : MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ι → Filtration ℝ≥0 mΩ)
    (A : (i : ι) → AvramDividend.Classical.SpectrallyNegativeLevy P (F i))
    (hI : iIndepFun (fun i w t => (A i).X t w) P) :
    ∃ Fjoint : Filtration ℝ≥0 mΩ,
      ∃ B : ι → AvramDividend.Classical.SpectrallyNegativeLevy P Fjoint,
        ∀ i, (B i).X = (A i).X ∧ (B i).ν = (A i).ν ∧ (B i).c = (A i).c ∧ (B i).σ = (A i).σ := by sorry

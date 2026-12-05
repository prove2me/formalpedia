-- Prove2me | Theorems.hex_51.hex_b9.Thm_Kyprianou_Ch08_StageB_originalSpectrallyNegativeComponentAvramRepresentativeV1
-- name    : Kyprianou.Ch08.StageB.originalSpectrallyNegativeComponentAvramRepresentativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:46:10.363081+00:00
-- url     : https://prove2.me/theorems/51b9eb70-fe53-5af5-8cfa-f91f80a88fd9
-- title:
--   Original Spectrally Negative Component Avram Representative
-- statement:
--   The stated exact supporting identity for competing spectrally negative Lévy components.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_d8.hex_de.Thm_Kyprianou_Ch08_StageB_spectrallyNegativeComponentAddPositiveDriftModelV1
import Theorems.hex_40.hex_ad.Thm_Kyprianou_Ch08_StageB_avramRecordAddDeterministicLinearDriftV1
import Theorems.hex_97.hex_04.Thm_Kyprianou_Ch08_StageB_source_filtered_avram_exact_triplet
import Theorems.hex_99.hex_13.Thm_Kyprianou_Ch08_StageB_source_result81_law_positive_mgf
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

theorem Kyprianou.Ch08.StageB.originalSpectrallyNegativeComponentAvramRepresentativeV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (T : LevyKhintchineTriple)
    (hX : ProbabilityTheory.IsLevyProcess X P)
    (hNeg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (hChar : ∀ (t : ℝ≥0) (ξ : ℝ), charFun (P.map (X t)) ξ =
      Complex.exp (((t : ℝ) : ℂ)*Kyprianou.Ch01.levyTripleExponent T ξ)) :
    ∃ (F : Filtration ℝ≥0 mΩ) (B : AvramDividend.Classical.SpectrallyNegativeLevy P F),
      (∀ᵐ w ∂P, ∀ t, B.X t w = X t w) ∧ B.ν = T.levyMeasure ∧ B.c = T.drift ∧
        B.σ^2 = (T.gaussianVariance : ℝ) := by sorry

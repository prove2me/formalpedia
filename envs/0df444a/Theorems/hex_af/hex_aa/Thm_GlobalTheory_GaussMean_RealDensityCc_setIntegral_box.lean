-- Prove2me | Theorems.hex_af.hex_aa.Thm_GlobalTheory_GaussMean_RealDensityCc_setIntegral_box
-- name    : GlobalTheory.GaussMean.RealDensityCc.setIntegral_box
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:38:48.817323+00:00
-- url     : https://prove2.me/theorems/afaa397e-e561-5962-9524-f6b610954ccd
-- title:
--   Real Density Cc: set Integral box
-- statement:
--   The Real Density Cc construction uses the set Integral box property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ArchimedeanDensityProductTestFunctionAtSign.lean#L70-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ArchimedeanDensityProductTestFunctionAtSign.lean#L70-L90

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_de.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureGaussian
import Definitions.hex_07.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualMeasureRealDiagonal
import Definitions.hex_61.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexCoordinatesMeasurePreserving
import Definitions.hex_42.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuous
import Definitions.hex_97.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ArchimedeanDensityProductTestFunctionAtSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.GaussMean Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.RealDensityCc
open GlobalTheory.GaussMean.RealDensity GlobalTheory.GaussMean.Density Filter Topology

theorem GlobalTheory.GaussMean.RealDensityCc.setIntegral_box {ι : Type} [Fintype ι] {X : Type} [MeasureSpace X] [SigmaFinite (volume : Measure X)]
    (q : ι → X → ℝ) (hq : ∀ v, Measurable (q v)) (φ : ι → X → ℝ) (a c : ι → ℝ) :
    ∫ y in (fun (y : ι → X) (v : ι) => q v (y v)) ⁻¹' Set.Icc a c, ∏ v, φ v (y v) =
      ∏ v, ∫ y in q v ⁻¹' Set.Icc (a v) (c v), φ v y := by sorry

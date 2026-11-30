-- Prove2me | Theorems.hex_70.hex_f9.Thm_GlobalTheory_CompanionTheory_SW_Dil_pi_map_scale
-- name    : GlobalTheory.CompanionTheory.SW.Dil.pi_map_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:29:53.258821+00:00
-- url     : https://prove2.me/theorems/70f9fc39-9d2b-50bd-87c2-32f92f0b471a
-- title:
--   Dil: pi map scale
-- statement:
--   The Dil construction uses the pi map scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/LocalRankOneDensityUniformizerPower.lean#L15-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/LocalRankOneDensityUniformizerPower.lean#L15-L27

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_27.hex_9e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CoordinateHaarMeasureStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_3a.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberMeasuresSupportStatement
import Definitions.hex_72.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarModulusProductFormulaTotallyReal
import Definitions.hex_1f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FinprodLocalDifferentIdealNormEqDiscr
import Definitions.hex_70.hex_8a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalRankOneDensityUniformizerPower
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Dil

theorem GlobalTheory.CompanionTheory.SW.Dil.pi_map_scale {ι X : Type} [Fintype ι] [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (f : X → X) (hf : Measurable f) (c : ℝ≥0) (h : μ.map f = c • μ) :
    (Measure.pi fun _ : ι => μ).map (fun x i => f (x i)) =
      (c ^ Fintype.card ι) • Measure.pi fun _ : ι => μ := by sorry

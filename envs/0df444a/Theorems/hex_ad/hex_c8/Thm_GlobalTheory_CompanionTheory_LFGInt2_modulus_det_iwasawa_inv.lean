-- Prove2me | Theorems.hex_ad.hex_c8.Thm_GlobalTheory_CompanionTheory_LFGInt2_modulus_det_iwasawa_inv
-- name    : GlobalTheory.CompanionTheory.LFGInt2.modulus_det_iwasawa_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:04:57.903692+00:00
-- url     : https://prove2.me/theorems/adc80b10-5639-58fd-814f-2e17e0150f04
-- title:
--   LFGInt2: modulus det iwasawa inv
-- statement:
--   The LFGInt2 construction uses the modulus det iwasawa inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDoubleIntegralIdentity.lean#L17-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalDoubleIntegralIdentity.lean#L17-L40

import Mathlib
import Definitions.hex_10.hex_91.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_GaugeTopology_GTorus
import Definitions.hex_2f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionGlTwoHoldsStatement
import Definitions.hex_6d.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaCoordinatesBoundedRegionStatement
import Definitions.hex_3f.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaRegionMeasureBoundStatement
import Definitions.hex_d4.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerIwasawaGrowthBoundStatement
import Definitions.hex_cd.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeometricSumBelowThresholdStatement
import Definitions.hex_0e.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaSumMeasureEstimateStatement
import Definitions.hex_27.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDoubleIntegralIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LFGInt2

theorem GlobalTheory.CompanionTheory.LFGInt2.modulus_det_iwasawa_inv : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] (x : F) (a b : Fˣ) (κ : GL (Fin 2) F), κ ∈ GLnLocal.integralGL F 2 → (modulus ((Matrix.GeneralLinearGroup.det (Ad3.uni2 x * Ad3.dg2 a b * κ)⁻¹ : Fˣ) : F) : ℝ) = ((modulus (a : F) : ℝ) * (modulus (b : F) : ℝ))⁻¹ := by sorry

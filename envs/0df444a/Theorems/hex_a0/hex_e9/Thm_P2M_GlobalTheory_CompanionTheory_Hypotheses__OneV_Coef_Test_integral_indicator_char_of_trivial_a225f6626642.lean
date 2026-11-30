-- Prove2me | Theorems.hex_a0.hex_e9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_trivial_a225f6626642
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_trivial_a225f6626642
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:41:28.14952+00:00
-- url     : https://prove2.me/theorems/a0e9ed62-6e92-40a2-9b7a-c17ba75fc2e2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char of trivial a225f6626642: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char of trivial a225f6626642 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test integral indicator char of trivial a225f6626642 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L17-L21

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_cd.hex_cb.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_NonarchimedeanSelfdualMeasurePi
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_trivial_a225f6626642 (μ : Measure G) (H : AddSubgroup G)
    (hH : MeasurableSet (H : Set G)) (χ : G → ℂ) (h1 : ∀ x ∈ H, χ x = 1) :
    ∫ x, (H : Set G).indicator χ x ∂μ = ((μ (H : Set G)).toReal : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«integral_indicator_char_of_trivial» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_integral_indicator_char_of_trivial_a225f6626642

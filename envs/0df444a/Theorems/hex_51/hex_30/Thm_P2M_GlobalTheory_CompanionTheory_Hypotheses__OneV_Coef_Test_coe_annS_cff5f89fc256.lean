-- Prove2me | Theorems.hex_51.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_annS_cff5f89fc256
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_annS_cff5f89fc256
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:56.357563+00:00
-- url     : https://prove2.me/theorems/5130218e-6e69-5a8f-9b5e-53b9682739e0
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe ann S cff5f89fc256: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe ann S cff5f89fc256
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe ann S cff5f89fc256 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe ann S cff5f89fc256 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L103-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L103-L104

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
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_annS_cff5f89fc256 (ψ : AddChar (AF F) ℂ) (v : HeightOneSpectrum (𝓞 F)) (U : Set (Fv F v)) :
    (annS ψ v U : Set (Fv F v)) = annV ψ v U := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«coe_annS» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_annS_cff5f89fc256

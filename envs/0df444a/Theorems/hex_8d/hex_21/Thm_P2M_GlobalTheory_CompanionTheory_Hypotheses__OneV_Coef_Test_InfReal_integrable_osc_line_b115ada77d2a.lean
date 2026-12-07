-- Prove2me | Theorems.hex_8d.hex_21.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_integrable_osc_line_b115ada77d2a
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_integrable_osc_line_b115ada77d2a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:12.744283+00:00
-- url     : https://prove2.me/theorems/8d21586e-be1f-5a4d-89fb-f42d858e5556
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real integrable osc line b115ada77d2a: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real integrable osc line
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real integrable osc line b115ada77d2a construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real integrable osc line b115ada77d2a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NumberFieldApproximateIdentity.lean#L25-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NumberFieldApproximateIdentity.lean#L25-L51

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_00.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IntegralIndicatorCharOfTrivial
import Definitions.hex_b6.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CharEqOneOfNear
import Definitions.hex_5e.hex_af.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SelfDualMap
import Definitions.hex_89.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_NumberFieldApproximateIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test
open scoped TensorProduct ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Test.InfReal

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_integrable_osc_line_b115ada77d2a {c a : ℝ} (hc : 0 < c) (ha : a ≠ 0) :
    Integrable (fun s : ℝ => ∫ y : ℝ, ((bumpLine (c * y) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((a * (y * s) : ℝ) : ℂ))) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«InfReal».«integrable_osc_line» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_integrable_osc_line_b115ada77d2a

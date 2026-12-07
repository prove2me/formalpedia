-- Prove2me | Theorems.hex_6f.hex_d4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_exists_bumps_fe8d6d588910
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_exists_bumps_fe8d6d588910
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:53.004781+00:00
-- url     : https://prove2.me/theorems/6fd4adf3-c7d9-542c-b777-1ffac938b798
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real exists bumps fe8d6d588910: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real exists bumps fe8d6d588910
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real exists bumps fe8d6d588910 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test Inf Real exists bumps fe8d6d588910 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NumberFieldApproximateIdentity.lean#L53-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/NumberFieldApproximateIdentity.lean#L53-L92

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_exists_bumps_fe8d6d588910 (P : Type) [Fintype P] (a : P → ℝ) (ha : ∀ w, a w ≠ 0) :
    ∃ g : ℕ → (P → ℝ) → ℝ, (∀ k, Continuous (g k) ∧ HasCompactSupport (g k) ∧ (∀ x, 0 ≤ g k x) ∧ 0 < ∫ x, g k x) ∧ (∀ k, tsupport (g k) ⊆ Metric.closedBall 0 (1 / ((k : ℝ) + 1))) ∧ ∀ k, Integrable (fun t : P → ℝ => ∫ x, (g k x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((∑ w, a w * (x w * t w) : ℝ) : ℂ))) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«InfReal».«exists_bumps» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_InfReal_exists_bumps_fe8d6d588910

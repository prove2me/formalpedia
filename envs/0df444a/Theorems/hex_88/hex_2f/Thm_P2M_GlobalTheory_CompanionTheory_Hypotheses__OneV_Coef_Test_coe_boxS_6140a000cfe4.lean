-- Prove2me | Theorems.hex_88.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_boxS_6140a000cfe4
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_boxS_6140a000cfe4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:19:50.25913+00:00
-- url     : https://prove2.me/theorems/882fe416-27d2-544f-a8e3-a7cf66e90c71
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe box S 6140a000cfe4: P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe box S 6140a000cfe4
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe box S 6140a000cfe4 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Test coe box S 6140a000cfe4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L119-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IntegralIndicatorCharOfTrivial.lean#L119-L121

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_boxS_6140a000cfe4 (S : Finset (HeightOneSpectrum (𝓞 F)))
    (U : ∀ v : HeightOneSpectrum (𝓞 F), AddSubgroup (Fv F v)) :
    (boxS S U : Set (Af F)) = Coef.boxA S fun v => (U v : Set (Fv F v)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Test».«coe_boxS» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Test_coe_boxS_6140a000cfe4

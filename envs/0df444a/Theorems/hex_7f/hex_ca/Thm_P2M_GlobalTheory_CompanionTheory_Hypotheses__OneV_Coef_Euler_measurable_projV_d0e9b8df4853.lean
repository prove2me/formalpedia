-- Prove2me | Theorems.hex_7f.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurable_projV_d0e9b8df4853
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurable_projV_d0e9b8df4853
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:08:36.166432+00:00
-- url     : https://prove2.me/theorems/7fcaeef6-da85-561a-8d8f-2077eb56b446
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable proj V d0e9b8df4853: P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable proj V d0e9b8df4853
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable proj V d0e9b8df4853 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable proj V d0e9b8df4853 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableProjInf.lean#L29-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableProjInf.lean#L29-L42

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_26.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureIntegral
import Definitions.hex_f7.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableProjInf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.Hypotheses₂.OneV
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.Euler
open GlobalTheory.CompanionTheory.SW
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurable_projV_d0e9b8df4853 [Module.Finite F E] {d : ℕ} (b : Module.Basis (Fin d) F E) (n M : ℕ)
    (v : HeightOneSpectrum (𝓞 F)) :
    Measurable (fun X : Fin n → Fin M → AF F ⊗[F] E =>
      HeckeCharacterZeroLocus.SiegelWeilU.projV v (HeckeCharacterZeroLocus.SiegelWeilU.projFin X)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Euler».«measurable_projV» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurable_projV_d0e9b8df4853

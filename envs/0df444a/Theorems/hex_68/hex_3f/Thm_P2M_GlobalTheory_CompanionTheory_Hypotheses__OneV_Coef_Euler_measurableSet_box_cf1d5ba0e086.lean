-- Prove2me | Theorems.hex_68.hex_3f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurableSet_box_cf1d5ba0e086
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurableSet_box_cf1d5ba0e086
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:46:25.663053+00:00
-- url     : https://prove2.me/theorems/683fc4a8-0e7d-5505-8a21-a2442e140c55
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable Set box cf1d5ba0e086: P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable Set box cf1d5ba0e086
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable Set box cf1d5ba0e086 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Euler measurable Set box cf1d5ba0e086 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableProjInf.lean#L44-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/MeasurableProjInf.lean#L44-L55

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_26.hex_42.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureIntegral
import Definitions.hex_f7.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableProjInf
import Theorems.hex_3d.hex_12.Thm_GlobalTheory_CompanionTheory_SW_EulerBox_measurableSet_box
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurableSet_box_cf1d5ba0e086 [Module.Finite F E] {d : ℕ} (b : Module.Basis (Fin d) F E) (n M : ℕ)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin n → Fin M → Fv F v ⊗[F] E))
    (hA : ∀ v, MeasurableSet (A v)) (hS : ∀ v, v ∉ S → A v = HeckeCharacterZeroLocus.SiegelWeilU.latV b v) :
    MeasurableSet {X : Fin n → Fin M → AF F ⊗[F] E |
      ∀ v, HeckeCharacterZeroLocus.SiegelWeilU.projV v (HeckeCharacterZeroLocus.SiegelWeilU.projFin X) ∈ A v} := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«Euler».«measurableSet_box» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_Euler_measurableSet_box_cf1d5ba0e086

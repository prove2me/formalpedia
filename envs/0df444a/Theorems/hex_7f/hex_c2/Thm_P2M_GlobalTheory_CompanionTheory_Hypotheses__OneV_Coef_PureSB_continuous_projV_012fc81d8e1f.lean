-- Prove2me | Theorems.hex_7f.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_continuous_projV_012fc81d8e1f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_continuous_projV_012fc81d8e1f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:58:48.75048+00:00
-- url     : https://prove2.me/theorems/7fc27acb-f819-5db1-bc67-136f6893c85b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB continuous proj V 012fc81d8e1f: P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB continuous proj V 012fc81d8e1f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB continuous proj V 012fc81d8e1f construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB continuous proj V 012fc81d8e1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L94-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L94-L107

import Mathlib
import Definitions.hex_37.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CoefS
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_17.hex_25.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PureCIsSchwartzBruhat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.OneV GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Coef.PureSB
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_continuous_projV_012fc81d8e1f (v : HeightOneSpectrum (𝓞 F)) {d M : ℕ} (b : Module.Basis (Fin d) F E) :
    Continuous (projV v : (Fin 1 → Fin M → Af F ⊗[F] E) → Fin 1 → Fin M → Fv F v ⊗[F] E) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«PureSB».«continuous_projV» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_continuous_projV_012fc81d8e1f

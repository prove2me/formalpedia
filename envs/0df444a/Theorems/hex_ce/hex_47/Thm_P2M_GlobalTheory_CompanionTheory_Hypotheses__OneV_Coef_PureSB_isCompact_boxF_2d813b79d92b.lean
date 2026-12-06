-- Prove2me | Theorems.hex_ce.hex_47.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isCompact_boxF_2d813b79d92b
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isCompact_boxF_2d813b79d92b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:58:51.259185+00:00
-- url     : https://prove2.me/theorems/ce47da12-b79f-532e-a2bf-b72e1e525c0b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Compact box F 2d813b79d92b: P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Compact box F 2d813b79d92b
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Compact box F 2d813b79d92b construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Compact box F 2d813b79d92b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L165-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L165-L184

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
variable {d M : ℕ} (b : Module.Basis (Fin d) F E) (S : Finset (HeightOneSpectrum (𝓞 F)))
  (A : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fin 1 → Fin M → Fv F v ⊗[F] E))

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isCompact_boxF_2d813b79d92b (hA : ∀ v, IsCompact (A v)) (hS : ∀ v, v ∉ S → A v = latV b v) :
    IsCompact (boxF A) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«PureSB».«isCompact_boxF» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isCompact_boxF_2d813b79d92b

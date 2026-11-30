-- Prove2me | Theorems.hex_bc.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isOpen_boxF_3ee1cf0b4b58
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isOpen_boxF_3ee1cf0b4b58
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:58:48.093744+00:00
-- url     : https://prove2.me/theorems/bc7715a8-d1c4-5ecc-8f62-d0da0038462f
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Open box F 3ee1cf0b4b58: P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Open box F 3ee1cf0b4b58
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Open box F 3ee1cf0b4b58 construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB is Open box F 3ee1cf0b4b58 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L130-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L130-L163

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isOpen_boxF_3ee1cf0b4b58 (hA : ∀ v, IsOpen (A v)) (hS : ∀ v, v ∉ S → A v = latV b v) : IsOpen (boxF A) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«PureSB».«isOpen_boxF» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_isOpen_boxF_3ee1cf0b4b58

-- Prove2me | Theorems.hex_63.hex_4b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_coord_projV_120c207a2bff
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_coord_projV_120c207a2bff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:58:53.573064+00:00
-- url     : https://prove2.me/theorems/634be6f8-eda2-5bd0-b5ce-5eb15a28dd29
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB coord proj V 120c207a2bff: P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB coord proj V 120c207a2bff
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB coord proj V 120c207a2bff construction uses the P2 M Global Theory Companion Theory Hypotheses  One V Coef Pure SB coord proj V 120c207a2bff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L89-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PureCIsSchwartzBruhat.lean#L89-L92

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_coord_projV_120c207a2bff (v : HeightOneSpectrum (𝓞 F)) {d M : ℕ} (b : Module.Basis (Fin d) F E)
    (X : Fin 1 → Fin M → Af F ⊗[F] E) (a : Fin 1) (i : Fin M) (k : Fin d) :
    coordH (Fv F v) b (projV v X a i) k = (coordH (Af F) b (X a i) k) v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«OneV».«Coef».«PureSB».«coord_projV» := P2M_GlobalTheory_CompanionTheory_Hypotheses__OneV_Coef_PureSB_coord_projV_120c207a2bff

-- Prove2me | Theorems.hex_a4.hex_33.Thm_GlobalTheory_CompanionTheory_ActTr_act_comm
-- name    : GlobalTheory.CompanionTheory.ActTr.act_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:39:36.437202+00:00
-- url     : https://prove2.me/theorems/a4334e97-4a66-5c71-abf8-33e7330ed778
-- title:
--   Act Tr: act comm
-- statement:
--   The Act Tr construction uses the act comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L137-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L137-L174

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_RealPar_HwGen_act_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.BCT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ActTr
variable {Γ Γ' Y P : Type} [Group Γ] [Group Γ'] [Group Y] [Group P]
variable [TopologicalSpace Γ] [IsTopologicalGroup Γ] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']

theorem GlobalTheory.CompanionTheory.ActTr.act_comm {e₁ : Γ →* Y} {e₂ : Γ' →* Y} {K₁ A₁ : Subgroup Γ} {K₂ A₂ : Subgroup Γ'} {f₁ : Γ → ℂ} {f₂ : Γ' → ℂ}
    {G : Y → ℂ} (hK₁ : IsCompact (K₁ : Set Γ)) (hKo₁ : IsOpen (K₁ : Set Γ)) (hA₁ : IsOpen (A₁ : Set Γ))
    (hK₂ : IsCompact (K₂ : Set Γ')) (hKo₂ : IsOpen (K₂ : Set Γ')) (hA₂ : IsOpen (A₂ : Set Γ'))
    (hf₁ : IsHecke A₁ f₁) (hf₂ : IsHecke A₂ f₂) (hG₁ : Sm e₁ G) (hG₂ : Sm e₂ G) (hc : ∀ x y, e₁ x * e₂ y = e₂ y * e₁ x) :
    act e₁ K₁ f₁ (act e₂ K₂ f₂ G) = act e₂ K₂ f₂ (act e₁ K₁ f₁ G) := by sorry

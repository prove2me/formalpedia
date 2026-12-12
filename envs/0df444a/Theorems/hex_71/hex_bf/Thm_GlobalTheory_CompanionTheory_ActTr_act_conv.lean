-- Prove2me | Theorems.hex_71.hex_bf.Thm_GlobalTheory_CompanionTheory_ActTr_act_conv
-- name    : GlobalTheory.CompanionTheory.ActTr.act_conv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:35:01.908151+00:00
-- url     : https://prove2.me/theorems/71bf45e7-d0a0-54e0-a3e5-aa531691a323
-- title:
--   Act Tr: act conv
-- statement:
--   The Act Tr construction uses the act conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L176-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HintConstMul.lean#L176-L214

import Mathlib
import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_c7.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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

theorem GlobalTheory.CompanionTheory.ActTr.act_conv {e : Γ →* Y} {K A B : Subgroup Γ} {f g : Γ → ℂ} {G : Y → ℂ} (hK : IsCompact (K : Set Γ))
    (hKo : IsOpen (K : Set Γ)) (hA : IsOpen (A : Set Γ)) (hB : IsOpen (B : Set Γ)) (hf : IsHecke A f) (hg : IsHecke B g)
    (hG : Sm e G) :
    act e K (fun m => hint K fun m' => f m' * g (m'⁻¹ * m)) G = act e K f (act e K g G) := by sorry

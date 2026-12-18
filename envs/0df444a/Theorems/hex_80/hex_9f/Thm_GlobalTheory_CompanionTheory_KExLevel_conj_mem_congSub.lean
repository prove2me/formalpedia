-- Prove2me | Theorems.hex_80.hex_9f.Thm_GlobalTheory_CompanionTheory_KExLevel_conj_mem_congSub
-- name    : GlobalTheory.CompanionTheory.KExLevel.conj_mem_congSub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:54:11.653881+00:00
-- url     : https://prove2.me/theorems/809f9a4a-b84f-570f-aeeb-f7df8edd5d96
-- title:
--   KEx Level: conj mem cong Sub
-- statement:
--   The KEx Level construction uses the conj mem cong Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactLevelExists.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactLevelExists.lean#L97-L101

import Mathlib
import Definitions.hex_6d.hex_3b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_IsPairLevel
import Definitions.hex_d6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBallSubset
import Definitions.hex_9e.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSat2InvTConj
import Definitions.hex_00.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsNormalisedOfDualIsConj
import Definitions.hex_3f.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockIntegralIff
import Definitions.hex_ed.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockInverseIntegralIff
import Definitions.hex_49.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactLevelExists
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_7c.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_cw
import Theorems.hex_0a.hex_25.Thm_GlobalTheory_BCT_StTwLevel_conj_mem_congSub
import Theorems.hex_57.hex_07.Thm_GlobalTheory_CompanionTheory_ThetaSatPair_embT_cw
import Theorems.hex_98.hex_29.Thm_GlobalTheory_CompanionTheory_ThetaSatPair_invT_symm
import Theorems.hex_f9.hex_b5.Thm_GlobalTheory_DualSwap_invT_val
import Theorems.hex_b6.hex_23.Thm_GlobalTheory_Ker_CongTop_isOpen_congSub
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a2.hex_ba.Thm_GlobalTheory_PrincCong_exists_mat_subset
import Theorems.hex_9a.hex_ef.Thm_GlobalTheory_PrincCong_isOpen_congSub
import Theorems.hex_c9.hex_d4.Thm_GlobalTheory_PrincCong_mem_congSub_iff
import Theorems.hex_59.hex_7e.Thm_GlobalTheory_SplitFlip_invT_val
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.Bc.ArchbcB.B
open GlobalTheory.PrincCong (congSub mem_congSub_iff isOpen_congSub exists_mat_subset)
open GlobalTheory.LFun.ConjPlace (invT invT_val mem_iff_invT map_mem_Ov_iff)
open GlobalTheory.ThetaSatake (cw cloc)
open GlobalTheory.CompanionTheory.ThetaSatPair (embT_cw invT_symm)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KExLevel
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.KExLevel.conj_mem_congSub (w : Pl E) (n k : ℕ) {x g : GLw n w} (hx : x ∈ KGL w n) (hg : g ∈ congSub w n k) :
    x * g * x⁻¹ ∈ congSub w n k := by sorry

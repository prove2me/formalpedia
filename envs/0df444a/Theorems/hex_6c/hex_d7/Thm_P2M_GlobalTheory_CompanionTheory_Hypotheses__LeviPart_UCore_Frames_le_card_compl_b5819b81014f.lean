-- Prove2me | Theorems.hex_6c.hex_d7.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_le_card_compl_b5819b81014f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_le_card_compl_b5819b81014f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T19:33:08.223877+00:00
-- url     : https://prove2.me/theorems/6cd75efc-9448-57d2-bba2-1be1450ce2e2
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames le card compl b5819b81014f: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames le card compl b5819b81014f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames le card compl b5819b81014f construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Frames le card compl b5819b81014f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L211-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConstantTermRestrictSmoothModerate.lean#L211-L223

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_9b.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviNormalizesUnipotentVariant
import Definitions.hex_da.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbRelAtRealPlaceOfUnitaryEmbedding
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_00.hex_56.Def_GroundTheory_LocalFields_CompleteTrivialLocal
import Definitions.hex_d6.hex_d5.Def_GroundTheory_PAdicHodge_Admissible
import Definitions.hex_6e.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConstantTermRestrictSmoothModerate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Frames
open Formalism.REAL
variable {n n' : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_le_card_compl_b5819b81014f {A : Matrix (Fin n) (Fin n') ℂ} (hA : Function.Injective A.mulVec) (S : Set (Fin n))
    [Fintype (Sᶜ : Set (Fin n))] (h0 : ∀ i ∈ S, ∀ c, A i c = 0) : n' ≤ Fintype.card (Sᶜ : Set (Fin n)) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Frames».«le_card_compl» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Frames_le_card_compl_b5819b81014f

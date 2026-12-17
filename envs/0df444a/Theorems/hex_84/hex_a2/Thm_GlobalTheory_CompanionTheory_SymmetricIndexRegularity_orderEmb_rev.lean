-- Prove2me | Theorems.hex_84.hex_a2.Thm_GlobalTheory_CompanionTheory_SymmetricIndexRegularity_orderEmb_rev
-- name    : GlobalTheory.CompanionTheory.SymmetricIndexRegularity.orderEmb_rev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:01:48.527375+00:00
-- url     : https://prove2.me/theorems/84a2fb86-90e4-50c3-9a3f-a88698fca139
-- title:
--   Symmetric Index Regularity: order Emb rev
-- statement:
--   The Symmetric Index Regularity construction uses the order Emb rev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationQuotientSeparatedDvd.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalizationQuotientSeparatedDvd.lean#L14-L23

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_b6.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationQuotientSeparatedDvd
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_20.hex_41.Thm_GlobalTheory_InertThetaCompare_Good_rev
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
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
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SymmetricIndexRegularity

theorem GlobalTheory.CompanionTheory.SymmetricIndexRegularity.orderEmb_rev {n m : ℕ} (S : Finset (Fin n)) (h : S.card = m) (hS : ∀ i ∈ S, i.rev ∈ S) (j : Fin m) :
    S.orderEmbOfFin h j.rev = (S.orderEmbOfFin h j).rev := by sorry

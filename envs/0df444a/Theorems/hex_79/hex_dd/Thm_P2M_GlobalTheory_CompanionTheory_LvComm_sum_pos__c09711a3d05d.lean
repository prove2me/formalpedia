-- Prove2me | Theorems.hex_79.hex_dd.Thm_P2M_GlobalTheory_CompanionTheory_LvComm_sum_pos__c09711a3d05d
-- name    : P2M_GlobalTheory_CompanionTheory_LvComm_sum_pos__c09711a3d05d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:56:14.795419+00:00
-- url     : https://prove2.me/theorems/79dd39af-cd3e-5b71-bbd6-bc6872951380
-- title:
--   P2 M Global Theory Companion Theory Lv Comm sum pos  c09711a3d05d: P2 M Global Theory Companion Theory Lv Comm sum pos  c09711a3d05d
-- statement:
--   The P2 M Global Theory Companion Theory Lv Comm sum pos  c09711a3d05d construction uses the P2 M Global Theory Companion Theory Lv Comm sum pos  c09711a3d05d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L83-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviCommuteUnipotentBoundary.lean#L83-L88

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_e1.hex_0f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_CanonicalAnticommutationRelationsConsequence
import Definitions.hex_30.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviCommuteUnipotentBoundary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open Formalism.REAL (GlRel)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvComm

theorem P2M_GlobalTheory_CompanionTheory_LvComm_sum_pos__c09711a3d05d {n : ℕ} {M : Type*} [AddCommMonoid M] (g : Fin n → Fin n → M) (h : ∀ a b, ¬a < b → g a b = 0) :
    ∑ a, ∑ b, g a b = ∑ i : Pos n, g i.1.1 i.1.2 := by sorry

alias «GlobalTheory».«CompanionTheory».«LvComm».«sum_pos'» := P2M_GlobalTheory_CompanionTheory_LvComm_sum_pos__c09711a3d05d

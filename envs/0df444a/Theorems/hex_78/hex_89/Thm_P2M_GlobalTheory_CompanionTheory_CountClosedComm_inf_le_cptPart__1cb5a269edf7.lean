-- Prove2me | Theorems.hex_78.hex_89.Thm_P2M_GlobalTheory_CompanionTheory_CountClosedComm_inf_le_cptPart__1cb5a269edf7
-- name    : P2M_GlobalTheory_CompanionTheory_CountClosedComm_inf_le_cptPart__1cb5a269edf7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:01:40.589511+00:00
-- url     : https://prove2.me/theorems/788992bb-6b09-503e-b8db-731284dfff38
-- title:
--   P2 M Global Theory Companion Theory Count Closed Comm inf le cpt Part  1cb5a269edf7: P2 M Global Theory Companion Theory Count Closed Comm inf le cpt Part  1cb5a269edf7
-- statement:
--   The P2 M Global Theory Companion Theory Count Closed Comm inf le cpt Part  1cb5a269edf7 construction uses the P2 M Global Theory Companion Theory Count Closed Comm inf le cpt Part  1cb5a269edf7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTorsionLatticeCompact.lean#L78-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteTorsionLatticeCompact.lean#L78-L83

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_73.hex_dd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaC
import Definitions.hex_45.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteTorsionLatticeCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CountClosedComm

theorem P2M_GlobalTheory_CompanionTheory_CountClosedComm_inf_le_cptPart__1cb5a269edf7 {G : Type} [Group G] [TopologicalSpace G] [T2Space G] (T L : Subgroup G)
    (hL : IsCompact (L : Set G)) : T ⊓ L ≤ cptPart T := by sorry

alias «GlobalTheory».«CompanionTheory».«CountClosedComm».«inf_le_cptPart'» := P2M_GlobalTheory_CompanionTheory_CountClosedComm_inf_le_cptPart__1cb5a269edf7

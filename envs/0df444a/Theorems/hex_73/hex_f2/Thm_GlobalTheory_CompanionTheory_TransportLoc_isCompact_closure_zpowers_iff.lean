-- Prove2me | Theorems.hex_73.hex_f2.Thm_GlobalTheory_CompanionTheory_TransportLoc_isCompact_closure_zpowers_iff
-- name    : GlobalTheory.CompanionTheory.TransportLoc.isCompact_closure_zpowers_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:40:59.08561+00:00
-- url     : https://prove2.me/theorems/73f2adec-e467-551f-a830-9aeb4ee4316c
-- title:
--   Transport Loc: is Compact closure zpowers iff
-- statement:
--   The Transport Loc construction uses the is Compact closure zpowers iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalConditionsOfEquiv.lean#L101-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalConditionsOfEquiv.lean#L101-L107

import Mathlib
import Definitions.hex_12.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_LocCompareSplit
import Definitions.hex_5d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemTwCentSwTw
import Definitions.hex_70.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConditionsOfEquiv
import Theorems.hex_53.hex_32.Thm_GlobalTheory_CptPartRestr_isCompact_closure_zpowers_iff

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
open PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.G8.Fin GlobalTheory.CompanionTheory.LocalHypotheses
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TransportLoc
variable {G G' : Type} [Group G] [Group G']
variable [TopologicalSpace G] [TopologicalSpace G']

theorem GlobalTheory.CompanionTheory.TransportLoc.isCompact_closure_zpowers_iff (e : G ≃ₜ* G') (t : G) :
    IsCompact (closure (Subgroup.zpowers t : Set G)) ↔
      IsCompact (closure (Subgroup.zpowers (e t) : Set G')) := by sorry

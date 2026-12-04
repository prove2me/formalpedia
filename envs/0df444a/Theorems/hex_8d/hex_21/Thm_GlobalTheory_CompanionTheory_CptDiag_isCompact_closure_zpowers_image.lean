-- Prove2me | Theorems.hex_8d.hex_21.Thm_GlobalTheory_CompanionTheory_CptDiag_isCompact_closure_zpowers_image
-- name    : GlobalTheory.CompanionTheory.CptDiag.isCompact_closure_zpowers_image
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T19:06:41.987492+00:00
-- url     : https://prove2.me/theorems/8d217ed0-2cb1-5c81-87b9-c4dca750a844
-- title:
--   Cpt Diag: is Compact closure zpowers image
-- statement:
--   The Cpt Diag construction uses the is Compact closure zpowers image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactPartDiagonalMap.lean#L8-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CompactPartDiagonalMap.lean#L8-L17

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f3.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactPartDiagonalMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CptDiag

theorem GlobalTheory.CompanionTheory.CptDiag.isCompact_closure_zpowers_image {G G' : Type} [Group G] [Group G'] [TopologicalSpace G] [TopologicalSpace G']
    [T2Space G'] (φ : G →* G') (hφ : Continuous φ) (t : G)
    (ht : IsCompact (closure (Subgroup.zpowers t : Set G))) :
    IsCompact (closure (Subgroup.zpowers (φ t) : Set G')) := by sorry

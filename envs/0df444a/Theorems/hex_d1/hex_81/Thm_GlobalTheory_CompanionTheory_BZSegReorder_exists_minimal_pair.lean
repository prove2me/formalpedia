-- Prove2me | Theorems.hex_d1.hex_81.Thm_GlobalTheory_CompanionTheory_BZSegReorder_exists_minimal_pair
-- name    : GlobalTheory.CompanionTheory.BZSegReorder.exists_minimal_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:43:14.536639+00:00
-- url     : https://prove2.me/theorems/d181b6ee-bc4b-5a99-8499-7ee315a5869b
-- title:
--   BZSeg Reorder: exists minimal pair
-- statement:
--   The BZSeg Reorder construction uses the exists minimal pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L10-L23

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegReorder

theorem GlobalTheory.CompanionTheory.BZSegReorder.exists_minimal_pair {h : ℕ} (R : Fin h → Fin h → Prop) (hex : ∃ a b, a < b ∧ R a b) :
    ∃ a b, a < b ∧ R a b ∧ ∀ c, a < c → c < b → ¬ R c b := by sorry

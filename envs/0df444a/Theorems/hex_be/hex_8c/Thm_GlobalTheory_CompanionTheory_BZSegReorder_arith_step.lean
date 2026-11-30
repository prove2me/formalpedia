-- Prove2me | Theorems.hex_be.hex_8c.Thm_GlobalTheory_CompanionTheory_BZSegReorder_arith_step
-- name    : GlobalTheory.CompanionTheory.BZSegReorder.arith_step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:43:13.78661+00:00
-- url     : https://prove2.me/theorems/be8cfad4-5987-5cbe-8811-1d99446e259d
-- title:
--   BZSeg Reorder: arith step
-- statement:
--   The BZSeg Reorder construction uses the arith step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L25-L27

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

theorem GlobalTheory.CompanionTheory.BZSegReorder.arith_step {a b t h : ℕ} (ht : a + (t + 1) < b) (hb : b < h) :
    b - (t + 1) + 1 < h ∧ b - (t + 1) + 1 = b - t ∧ b - (t + 1) < b - t ∧ a < b - (t + 1) ∧ b - (t + 1) < b ∧ a + t < b := by sorry

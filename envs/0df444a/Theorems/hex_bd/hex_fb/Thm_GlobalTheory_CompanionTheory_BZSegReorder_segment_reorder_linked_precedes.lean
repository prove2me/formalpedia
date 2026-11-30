-- Prove2me | Theorems.hex_bd.hex_fb.Thm_GlobalTheory_CompanionTheory_BZSegReorder_segment_reorder_linked_precedes
-- name    : GlobalTheory.CompanionTheory.BZSegReorder.segment_reorder_linked_precedes
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:43:25.888269+00:00
-- url     : https://prove2.me/theorems/bdfbbb4b-cc41-5ed0-b13d-e237c1911085
-- title:
--   BZSeg Reorder: segment reorder linked precedes
-- statement:
--   The BZSeg Reorder construction uses the segment reorder linked precedes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L120-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L120-L134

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
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZSegReorder.segment_reorder_linked_precedes (hcomm : GlobalTheory.BZSeg.LUnlinkedComm k) (hswap : GlobalTheory.BZSeg.SwapProd k) {h N : ℕ} {Δ : Fin h → Segment k}
    {x : Fin h → IrrGL k} (hd : ∑ a, (x a).1 = N) (hL : ∀ i, IsLSeg (Δ i) (x i).rep)
    (hord : ∀ i j, i < j → ¬ (Δ i).Precedes (Δ j)) (hlk : ∃ i j, (Δ i).Linked (Δ j)) :
    ∃ (σ : Equiv.Perm (Fin h)) (j : ℕ) (hj : j + 1 < h) (p : j < h),
      (Δ (σ ⟨j + 1, hj⟩)).Precedes (Δ (σ ⟨j, p⟩)) ∧ Reach x hd σ := by sorry

-- Prove2me | Theorems.hex_b6.hex_19.Thm_GlobalTheory_CompanionTheory_BZSegReorder_segment_swap_unlinked_adjacent
-- name    : GlobalTheory.CompanionTheory.BZSegReorder.segment_swap_unlinked_adjacent
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:43:25.381628+00:00
-- url     : https://prove2.me/theorems/b619e147-2038-57ba-9870-1b54581821b5
-- title:
--   BZSeg Reorder: segment swap unlinked adjacent
-- statement:
--   The BZSeg Reorder construction uses the segment swap unlinked adjacent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L59-L66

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

theorem GlobalTheory.CompanionTheory.BZSegReorder.segment_swap_unlinked_adjacent (hcomm : GlobalTheory.BZSeg.LUnlinkedComm k) (hswap : GlobalTheory.BZSeg.SwapProd k) {h N : ℕ} (D : Fin h → Segment k)
    (y : Fin h → IrrGL k) (hy : ∑ a, (y a).1 = N) (hL : ∀ i, IsLSeg (D i) (y i).rep)
    (j : ℕ) (hj : j + 1 < h) (p : j < h) (hu : ¬ (D ⟨j, p⟩).Linked (D ⟨j + 1, hj⟩))
    (hd' : ∑ a, (y (Equiv.swap (⟨j, p⟩ : Fin h) ⟨j + 1, hj⟩ a)).1 = N) (M : ℕ)
    (hd2 : ∑ a, (![y ⟨j, p⟩, y ⟨j + 1, hj⟩] a).1 = M) (hd2' : ∑ a, (![y ⟨j + 1, hj⟩, y ⟨j, p⟩] a).1 = M) :
    Nonempty ((prodIrr y hy).Equiv (prodIrr (fun a => y (Equiv.swap (⟨j, p⟩ : Fin h) ⟨j + 1, hj⟩ a)) hd')) := by sorry

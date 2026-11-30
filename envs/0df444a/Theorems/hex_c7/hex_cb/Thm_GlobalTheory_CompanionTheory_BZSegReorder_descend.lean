-- Prove2me | Theorems.hex_c7.hex_cb.Thm_GlobalTheory_CompanionTheory_BZSegReorder_descend
-- name    : GlobalTheory.CompanionTheory.BZSegReorder.descend
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:42:58.089706+00:00
-- url     : https://prove2.me/theorems/c7cba488-8a09-56dc-acc3-08e55ad2728a
-- title:
--   BZSeg Reorder: descend
-- statement:
--   The BZSeg Reorder construction uses the descend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L93-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L93-L118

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

theorem GlobalTheory.CompanionTheory.BZSegReorder.descend (hcomm : GlobalTheory.BZSeg.LUnlinkedComm k) (hswap : GlobalTheory.BZSeg.SwapProd k) {h N : ℕ} {Δ : Fin h → Segment k}
    {x : Fin h → IrrGL k} (hd : ∑ a, (x a).1 = N) (hL : ∀ i, IsLSeg (Δ i) (x i).rep) (a b : ℕ) (hb : b < h)
    (hun : ∀ (c : ℕ) (hc : c < h), a < c → c < b → ¬ (Δ ⟨c, hc⟩).Linked (Δ ⟨b, hb⟩))
    (t : ℕ) (ht : a + t < b) :
    ∃ σ : Equiv.Perm (Fin h), Reach x hd σ ∧
      σ ⟨b - t, lt_of_le_of_lt (Nat.sub_le b t) hb⟩ = ⟨b, hb⟩ ∧ ∀ i : Fin h, i.1 < b - t → σ i = i := by sorry

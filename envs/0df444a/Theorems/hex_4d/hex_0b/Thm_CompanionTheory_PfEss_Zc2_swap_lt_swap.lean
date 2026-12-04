-- Prove2me | Theorems.hex_4d.hex_0b.Thm_CompanionTheory_PfEss_Zc2_swap_lt_swap
-- name    : CompanionTheory.PfEss.Zc2.swap_lt_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T01:16:54.797901+00:00
-- url     : https://prove2.me/theorems/4d0b8fda-a351-5a06-82f2-4c5ce7ef0388
-- title:
--   Zc2: swap lt swap
-- statement:
--   The Zc2 construction uses the swap lt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/SquareIntegrableSegments/SegmentReordering/ReorderCommon.lean#L201-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/SquareIntegrableSegments/SegmentReordering/ReorderCommon.lean#L201-L208

import Mathlib
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_12.hex_c4.Def_BuildAid_D1
import Definitions.hex_fd.hex_4f.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_SquareIntegrableSegments_SegmentReordering_ReorderCommon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open CompanionTheory CompanionTheory.PfEss CompanionTheory.PfEss.Zc2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.PfEss.Zc2.swap_lt_swap {h j : ℕ} (hj : j + 1 < h) {u v : Fin h} (hvu : v < u)
    (H : Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin h) ⟨j + 1, hj⟩ u < Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin h) ⟨j + 1, hj⟩ v) :
    v.1 = j ∧ u.1 = j + 1 := by sorry

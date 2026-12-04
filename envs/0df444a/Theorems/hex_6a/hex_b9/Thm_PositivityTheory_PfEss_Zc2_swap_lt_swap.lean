-- Prove2me | Theorems.hex_6a.hex_b9.Thm_PositivityTheory_PfEss_Zc2_swap_lt_swap
-- name    : PositivityTheory.PfEss.Zc2.swap_lt_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:41:42.057905+00:00
-- url     : https://prove2.me/theorems/6ab97b5b-8b35-595e-b40e-827f713541c8
-- title:
--   Zc2: swap lt swap
-- statement:
--   The Zc2 construction uses the swap lt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentProductEquivalence/ReorderCommon.lean#L201-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentProductEquivalence/ReorderCommon.lean#L201-L208

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquivStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_3b.hex_e3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentProductEquivalence_ReorderCommon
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
open PositivityTheory PositivityTheory.PfEss PositivityTheory.PfEss.Zc2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem PositivityTheory.PfEss.Zc2.swap_lt_swap {h j : ℕ} (hj : j + 1 < h) {u v : Fin h} (hvu : v < u)
    (H : Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin h) ⟨j + 1, hj⟩ u < Equiv.swap (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin h) ⟨j + 1, hj⟩ v) :
    v.1 = j ∧ u.1 = j + 1 := by sorry

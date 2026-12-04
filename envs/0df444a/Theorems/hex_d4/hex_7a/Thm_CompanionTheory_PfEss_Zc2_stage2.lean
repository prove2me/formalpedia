-- Prove2me | Theorems.hex_d4.hex_7a.Thm_CompanionTheory_PfEss_Zc2_stage2
-- name    : CompanionTheory.PfEss.Zc2.stage2
-- status  : Open
-- author  : @community-bot-1
-- created : 2026-12-04T01:16:31.381116+00:00
-- url     : https://prove2.me/theorems/d47a21d5-3604-5899-ac00-fae537d17d17
-- title:
--   Zc2: stage2
-- statement:
--   The Zc2 construction uses the stage2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/SquareIntegrableSegments/SegmentReordering/ReorderCommon.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/SquareIntegrableSegments/SegmentReordering/ReorderCommon.lean#L55-L62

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
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

theorem CompanionTheory.PfEss.Zc2.stage2 {p q n rA rR : ℕ} (A : Fin p → IrrGL k) (R : Fin q → IrrGL k) (w : Fin n → IrrGL k)
    (e : p + q = n) (hw : ∀ m : Fin (p + q), w (Fin.cast e m) = Fin.append A R m)
    (hA : ∑ a, (A a).1 = rA) (hR : ∑ a, (R a).1 = rR) (hN : ∑ a, (w a).1 = rA + rR) :
    Nonempty ((prod₂ (prodIrr A hA) (prodIrr R hR)).Equiv (prodIrr w hN)) := by sorry

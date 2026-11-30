-- Prove2me | Theorems.hex_5f.hex_25.Thm_GlobalTheory_Mem_GJModel_exists_all_lifts
-- name    : GlobalTheory.Mem.GJModel.exists_all_lifts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:39.546658+00:00
-- url     : https://prove2.me/theorems/5f25b68c-5aa7-5250-8713-d7047f248d84
-- title:
--   GJModel: exists all lifts
-- statement:
--   The GJModel construction uses the exists all lifts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsAllLifts.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsAllLifts.lean#L118-L128

import Mathlib
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ResCharThetaJetPlaceDegOne
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_88.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstMapInjective
import Definitions.hex_68.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsAllLifts
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GJModel
open Formalism.BasicNotions NumberField IsDedekindDomain

theorem GlobalTheory.Mem.GJModel.exists_all_lifts (B : Base) (C : Cols B) (cd : CDHaar) (u : B.Word)
    (hu : ∀ j, j ≤ B.R.m → Nonempty ((C.mem u).C.cls j)) :
    ∃ G : GJStage B C, G.cd = cd ∧ Nonempty G.jet.Sit ∧
      (∀ j, 1 ≤ j → j ≤ B.R.m → ∃ i, G.jet.jOf i = j) ∧ ∀ u w h, (G.gat u w h).FinClasses := by sorry

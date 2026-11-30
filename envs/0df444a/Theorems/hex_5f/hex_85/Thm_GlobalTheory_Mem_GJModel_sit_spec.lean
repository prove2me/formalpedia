-- Prove2me | Theorems.hex_5f.hex_85.Thm_GlobalTheory_Mem_GJModel_sit_spec
-- name    : GlobalTheory.Mem.GJModel.sit_spec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:37.043513+00:00
-- url     : https://prove2.me/theorems/5f851b2d-67c9-5c8c-a473-4dbc53fc5aca
-- title:
--   GJModel: sit spec
-- statement:
--   The GJModel construction uses the sit spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsAllLifts.lean#L130-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsAllLifts.lean#L130-L136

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

theorem GlobalTheory.Mem.GJModel.sit_spec {B : Base} {C : Cols B} (G : GJStage B C) (i : G.jet.Sit) :
    Nonempty ((C.mem (G.jetU i)).C.cls (G.jet.jOf i - 1)) ∧ Nonempty ((C.mem (G.jetU i)).C.cls (G.jet.jOf i)) ∧
      5 ≤ B.places.resChar (G.jetW i) ∧
      (B.host.cls (B.places.resChar (G.jetW i)) = .signal ∨ B.host.cls (B.places.resChar (G.jetW i)) = .inertClass) := by sorry

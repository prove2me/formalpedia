-- Prove2me | Theorems.hex_b3.hex_b3.Thm_GlobalTheory_Mem_RowsRestModel_model_buDef
-- name    : GlobalTheory.Mem.RowsRestModel.model_buDef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:50:43.357486+00:00
-- url     : https://prove2.me/theorems/b3b3b450-117c-5f9c-b549-aa2816283a82
-- title:
--   Rows Rest Model: model bu Def
-- statement:
--   The Rows Rest Model construction uses the model bu Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L330-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L330-L349

import Mathlib
import Definitions.hex_89.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTuple
import Definitions.hex_89.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemberFormsNonempty
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_13.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ModelLamPDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.RowsRestModel
open Formalism.BasicNotions NumberField
variable {B : Base}

theorem GlobalTheory.Mem.RowsRestModel.model_buDef {C : Cols B} {d : C.Tup → ℕ} (h : Fits C d) (n₀ a : ℕ) :
    Rows.BuDef (model h (d C.mu0) n₀ a).what₂ := by sorry

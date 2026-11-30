-- Prove2me | Theorems.hex_b3.hex_43.Thm_GlobalTheory_Mem_RowsRestModel_fits_of_rows
-- name    : GlobalTheory.Mem.RowsRestModel.fits_of_rows
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:52:34.145811+00:00
-- url     : https://prove2.me/theorems/b34352bc-902c-529a-94d9-289265292560
-- title:
--   Rows Rest Model: fits of rows
-- statement:
--   The Rows Rest Model construction uses the fits of rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ModelLamPDef.lean#L23-L37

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

theorem GlobalTheory.Mem.RowsRestModel.fits_of_rows {C : Cols B} (W : RowsRest B C) : Fits C (fun μ => Module.finrank ℂ (W.Amb μ)) := by sorry

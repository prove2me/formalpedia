-- Prove2me | Theorems.hex_bb.hex_75.Thm_GlobalTheory_Mem_Df_Model_nonempty_rowsDef
-- name    : GlobalTheory.Mem.Df.Model.nonempty_rowsDef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:05.092769+00:00
-- url     : https://prove2.me/theorems/bb75b51f-ba41-5747-8342-825c34fd8337
-- title:
--   Model: nonempty rows Def
-- statement:
--   The Model construction uses the nonempty rows Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NontrivialReferenceForms.lean#L325-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NontrivialReferenceForms.lean#L325-L344

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_a8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResCharConj
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_9b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNonnegShaOK
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyNStageProvisional
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Definitions.hex_53.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBaseDataAdmissible
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_bb.hex_e4.Def_Formalism_LocalToGlobal_Columns_RowFormsNZ
import Definitions.hex_f0.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NontrivialReferenceForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.RowsRestModel
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Df GlobalTheory.Mem.Df.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws) (hX : B.fields.Ok)
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Df.Model.nonempty_rowsDef (h : I.Ok) : Nonempty (RowsDef I l hX) := by sorry

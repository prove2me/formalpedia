-- Prove2me | Theorems.hex_d5.hex_68.Thm_GlobalTheory_Mem_Df_Model_exists_same
-- name    : GlobalTheory.Mem.Df.Model.exists_same
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:51.324684+00:00
-- url     : https://prove2.me/theorems/d568d454-6273-5858-9f43-356db828ad96
-- title:
--   Model: exists same
-- statement:
--   The Model construction uses the exists same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NontrivialReferenceForms.lean#L218-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NontrivialReferenceForms.lean#L218-L223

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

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

theorem GlobalTheory.Mem.Df.Model.exists_same (h : I.Ok) (u : B.Word) (a : I.ι) :
    ∃ g : MtCx I a ≃ₗ[ℂ] (I.perIn u a).Mt B.fields.emb B.embLL, ∀ F p, (g F).1 () p = F.1 (toRow I.sel (I.tup a) p.1.1) := by sorry

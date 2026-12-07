-- Prove2me | Theorems.hex_4f.hex_8d.Thm_GlobalTheory_PerQ_Model_not_rowVal_smul
-- name    : GlobalTheory.PerQ.Model.not_rowVal_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:08:34.859749+00:00
-- url     : https://prove2.me/theorems/4f8d9306-39e8-58c0-b29c-765db0506338
-- title:
--   Model: not row Val smul
-- statement:
--   The Model construction uses the not row Val smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsRowValNeZero.lean#L84-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/ExistsRowValNeZero.lean#L84-L97

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_fc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelsOverOfFamily
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_70.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodTupleConditionOfIdempotentZero
import Definitions.hex_a5.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsRowValNeZero
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.KerRat
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.Model
attribute [local instance] GlobalTheory.Mem.Col2.starE
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)

theorem GlobalTheory.PerQ.Model.not_rowVal_smul {u : B.Word} {a : I.ι} {G : (I.per l u a).Mt} (hG : RowVal I l u a G)
    (h0 : (I.perIn u a).rd B.fields.emb B.embLL G ≠ 0) {t : ℂ} (ht : t ∉ Set.range B.embLL) : ¬ RowVal I l u a (t • G) := by sorry

-- Prove2me | Theorems.hex_94.hex_02.Thm_GlobalTheory_BadCount_extAt_apply
-- name    : GlobalTheory.BadCount.extAt_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:14:35.565361+00:00
-- url     : https://prove2.me/theorems/9402edbe-ef87-5433-8d92-c360cb93fc14
-- title:
--   Bad Count: ext At apply
-- statement:
--   The Bad Count construction uses the ext At apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L94-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L94-L96

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
variable (D : D7)

theorem GlobalTheory.BadCount.extAt_apply (k : Fin 2) (z : ∀ v : D.nd.PlG k, GL (Fin D.R.r) (ZMod (D.host.g k))) (v : D.nd.PlG k) :
    extAt D k z ⟨k, v⟩ = z v := by sorry

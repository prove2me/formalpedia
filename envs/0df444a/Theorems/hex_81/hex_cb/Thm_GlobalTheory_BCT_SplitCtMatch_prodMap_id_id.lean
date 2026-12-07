-- Prove2me | Theorems.hex_81.hex_cb.Thm_GlobalTheory_BCT_SplitCtMatch_prodMap_id_id
-- name    : GlobalTheory.BCT.SplitCtMatch.prodMap_id_id
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:52:14.593688+00:00
-- url     : https://prove2.me/theorems/81cbee2d-47f3-5392-9f09-6971e026e651
-- title:
--   Split Ct Match: prod Map id id
-- statement:
--   The Split Ct Match construction uses the prod Map id id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L269-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceTwistedConstantTermMatches.lean#L269-L270

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralLeviConstantTermStatement
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralProductGroup
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_c4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjGLOfCharpolyEqOfSeparable
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SplitCtMatch

theorem GlobalTheory.BCT.SplitCtMatch.prodMap_id_id {A B : Type} [Group A] [Group B] :
    (MonoidHom.id A).prodMap (MonoidHom.id B) = MonoidHom.id (A × B) := by sorry

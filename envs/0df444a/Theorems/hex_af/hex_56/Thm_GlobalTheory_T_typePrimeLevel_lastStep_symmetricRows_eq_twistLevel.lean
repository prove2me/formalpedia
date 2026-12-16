-- Prove2me | Theorems.hex_af.hex_56.Thm_GlobalTheory_T_typePrimeLevel_lastStep_symmetricRows_eq_twistLevel
-- name    : GlobalTheory.T.typePrimeLevel_lastStep_symmetricRows_eq_twistLevel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:48:10.289858+00:00
-- url     : https://prove2.me/theorems/af5680aa-f026-548f-b91d-e83273a8a5ee
-- title:
--   T: type Prime Level last Step symmetric Rows eq twist Level
-- statement:
--   The T construction uses the type Prime Level last Step symmetric Rows eq twist Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeLevelLastStepSymmetricRowsEqTwistLevelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeLevelLastStepSymmetricRowsEqTwistLevelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeLevelLastStepSymmetricRowsEqTwistLevel
import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_18.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeLevelLastStepSymmetricRowsEqTwistLevelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.typePrimeLevel_lastStep_symmetricRows_eq_twistLevel : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m), X.Ok → Pr.Ok → Ch.Ok → levGTop Ch (rPsymF Ch) = twLt Ch R.m := by sorry

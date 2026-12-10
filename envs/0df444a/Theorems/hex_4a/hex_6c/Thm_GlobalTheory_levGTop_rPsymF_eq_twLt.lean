-- Prove2me | Theorems.hex_4a.hex_6c.Thm_GlobalTheory_levGTop_rPsymF_eq_twLt
-- name    : GlobalTheory.levGTop_rPsymF_eq_twLt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T13:02:16.101199+00:00
-- url     : https://prove2.me/theorems/4a6cad26-c2af-5a37-b0cb-c78090bf4600
-- title:
--   Global Theory: lev GTop r Psym F eq tw Lt
-- statement:
--   The Global Theory construction uses the lev GTop r Psym F eq tw Lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeLevelLastStepSymmetricRowsEqTwistLevel.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TypePrimeLevelLastStepSymmetricRowsEqTwistLevel.lean#L8-L16

import Definitions.hex_a0.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_XiAtPenultimateEqXiCpl1
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_60.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypePrimeLevelLastStepSymmetricRowsEqTwistLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.Mem.Col2
open GlobalTheory

theorem GlobalTheory.levGTop_rPsymF_eq_twLt : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (Ch : Chars X Pr R.m), X.Ok → Pr.Ok → Ch.Ok →
    levGTop Ch (rPsymF Ch) = twLt Ch R.m := by sorry

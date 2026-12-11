-- Prove2me | Theorems.hex_98.hex_16.Thm_GlobalTheory_T_ownPrime_isUnit_at_place
-- name    : GlobalTheory.T.ownPrime_isUnit_at_place
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:18:20.103867+00:00
-- url     : https://prove2.me/theorems/9816febb-a77e-5893-abbd-a2f72eddc68c
-- title:
--   T: own Prime is Unit at place
-- statement:
--   The T construction uses the own Prime is Unit at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OwnPrimeIsUnitAtPlaceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OwnPrimeIsUnitAtPlaceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OwnPrimeIsUnitAtPlace
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_66.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OwnPrimeIsUnitAtPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ownPrime_isUnit_at_place : OwnUnit := by sorry

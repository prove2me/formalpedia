-- Prove2me | Theorems.hex_49.hex_5f.Thm_GroundTheory_FunctionField_Divisor_finrank_L_zero
-- name    : GroundTheory.FunctionField.Divisor.finrank_L_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:46:39.966459+00:00
-- url     : https://prove2.me/theorems/495f2775-fa52-5ec0-8380-0ee6f8d60d9d
-- title:
--   Divisor: finrank L zero
-- statement:
--   The Divisor construction uses the finrank L zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L332-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L332-L334

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.FunctionField
open Module
variable (k K : Type*) [Field k] [Field K] [Algebra k K]
variable {k K}
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor

theorem GroundTheory.FunctionField.Divisor.finrank_L_zero : finrank k (L (0 : Divisor k K)) = finrank k (algebraicClosure k K) := by sorry

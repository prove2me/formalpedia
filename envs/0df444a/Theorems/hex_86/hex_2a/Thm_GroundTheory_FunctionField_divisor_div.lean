-- Prove2me | Theorems.hex_86.hex_2a.Thm_GroundTheory_FunctionField_divisor_div
-- name    : GroundTheory.FunctionField.divisor_div
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:48:05.715049+00:00
-- url     : https://prove2.me/theorems/862a4e49-6690-5ec4-b458-320d7aa4e53d
-- title:
--   Function Field: divisor div
-- statement:
--   The Function Field construction uses the divisor div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L80-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L80-L82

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

theorem GroundTheory.FunctionField.divisor_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    divisor (x / y) = (divisor x - divisor y : Divisor k K) := by sorry

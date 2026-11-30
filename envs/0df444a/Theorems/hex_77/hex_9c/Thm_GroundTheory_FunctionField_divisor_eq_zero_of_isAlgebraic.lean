-- Prove2me | Theorems.hex_77.hex_9c.Thm_GroundTheory_FunctionField_divisor_eq_zero_of_isAlgebraic
-- name    : GroundTheory.FunctionField.divisor_eq_zero_of_isAlgebraic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:47:46.926154+00:00
-- url     : https://prove2.me/theorems/779ca7b3-1c5f-49c3-b529-900500edc6e0
-- title:
--   Function Field: divisor eq zero of is Algebraic
-- statement:
--   The Function Field construction uses the divisor eq zero of is Algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L84-L86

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

theorem GroundTheory.FunctionField.divisor_eq_zero_of_isAlgebraic {x : K} (hx : IsAlgebraic k x) (hx0 : x ≠ 0) :
    divisor x = (0 : Divisor k K) := by sorry

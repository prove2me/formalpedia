-- Prove2me | Theorems.hex_c3.hex_ea.Thm_GroundTheory_FunctionField_Divisor_finrank_L_add_divisor
-- name    : GroundTheory.FunctionField.Divisor.finrank_L_add_divisor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:16:04.706127+00:00
-- url     : https://prove2.me/theorems/c3ea1ff2-5254-5549-8151-0388eaefee02
-- title:
--   Divisor: finrank L add divisor
-- statement:
--   The Divisor construction uses the finrank L add divisor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L191-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L191-L203

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
import Definitions.hex_54.hex_2e.Def_GroundTheory_FunctionField_Divisor
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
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
open Module Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable [IsFunctionField k K]
open GroundTheory.FunctionField.Divisor

theorem GroundTheory.FunctionField.Divisor.finrank_L_add_divisor (D : Divisor k K) {x : K} (hx : x ≠ 0) :
    finrank k (L (D + divisor x)) = finrank k (L D) := by sorry

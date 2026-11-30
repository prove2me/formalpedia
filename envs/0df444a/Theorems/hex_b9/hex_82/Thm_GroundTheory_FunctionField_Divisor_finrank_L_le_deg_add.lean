-- Prove2me | Theorems.hex_b9.hex_82.Thm_GroundTheory_FunctionField_Divisor_finrank_L_le_deg_add
-- name    : GroundTheory.FunctionField.Divisor.finrank_L_le_deg_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:34:17.020805+00:00
-- url     : https://prove2.me/theorems/b9822886-9a79-400f-a4a5-5f3ff03e2a97
-- title:
--   Divisor: finrank L le deg add
-- statement:
--   The Divisor construction uses the finrank L le deg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L336-L340
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L336-L340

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

theorem GroundTheory.FunctionField.Divisor.finrank_L_le_deg_add {D : Divisor k K} (hD : 0 ≤ D) :
    (finrank k (L D) : ℤ) ≤ deg D + finrank k (algebraicClosure k K) := by sorry

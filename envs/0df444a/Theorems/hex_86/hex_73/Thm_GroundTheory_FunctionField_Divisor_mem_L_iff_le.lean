-- Prove2me | Theorems.hex_86.hex_73.Thm_GroundTheory_FunctionField_Divisor_mem_L_iff_le
-- name    : GroundTheory.FunctionField.Divisor.mem_L_iff_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T22:34:11.732977+00:00
-- url     : https://prove2.me/theorems/8673f3be-57b9-4877-be43-d7cb0d1fc787
-- title:
--   Divisor: mem L iff le
-- statement:
--   The Divisor construction uses the mem L iff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L159-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/Divisor.lean#L159-L165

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

theorem GroundTheory.FunctionField.Divisor.mem_L_iff_le {D : Divisor k K} {z : K} (hz : z ≠ 0) :
    z ∈ L D ↔ 0 ≤ divisor z + D := by sorry

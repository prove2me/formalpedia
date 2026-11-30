-- Prove2me | Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
-- name    : GroundTheory.FunctionField.Pic.deg_mk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:16:03.655134+00:00
-- url     : https://prove2.me/theorems/613c2747-e67d-546c-9787-8d85bbd6bf44
-- title:
--   Pic: deg mk
-- statement:
--   The Pic construction uses the deg mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L220-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L220-L221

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
open GroundTheory.FunctionField.Pic

theorem GroundTheory.FunctionField.Pic.deg_mk (D : Divisor k K) :
    deg (QuotientAddGroup.mk D : Pic k K) = Divisor.deg D := by sorry

attribute [defeq] GroundTheory.FunctionField.Pic.deg_mk

-- Prove2me | Theorems.hex_96.hex_20.Thm_GroundTheory_FunctionField_Pic_finrank_L_eq_of_mk_eq
-- name    : GroundTheory.FunctionField.Pic.finrank_L_eq_of_mk_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:16:38.692582+00:00
-- url     : https://prove2.me/theorems/9620823e-6737-5dd3-a7cb-f6e40eba94d4
-- title:
--   Pic: finrank L eq of mk eq
-- statement:
--   The Pic construction uses the finrank L eq of mk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L223-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/DivisorDegree.lean#L223-L229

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

theorem GroundTheory.FunctionField.Pic.finrank_L_eq_of_mk_eq {D E : Divisor k K}
    (h : (QuotientAddGroup.mk D : Pic k K) = QuotientAddGroup.mk E) :
    finrank k (Divisor.L E) = finrank k (Divisor.L D) := by sorry

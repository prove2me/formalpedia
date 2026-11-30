-- Prove2me | Theorems.hex_6a.hex_24.Thm_GroundTheory_FunctionField_Place_finite_ord_pos
-- name    : GroundTheory.FunctionField.Place.finite_ord_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:17:50.393263+00:00
-- url     : https://prove2.me/theorems/6a248d87-dacd-42ab-9b23-edf61df154b8
-- title:
--   Place: finite ord pos
-- statement:
--   The Place construction uses the finite ord pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L310-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/FunctionField/ValuationAevalSubCoeffZeroLe.lean#L310-L330

import Mathlib
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_b7.hex_17.Def_GroundTheory_FunctionField_PlaceBasic
import Definitions.hex_a9.hex_fa.Def_GroundTheory_FunctionField_Approximation
import Definitions.hex_0a.hex_a5.Def_GroundTheory_FunctionField_ValuationAevalSubCoeffZeroLe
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
open Polynomial
variable {k K : Type*} [Field k] [Field K] [Algebra k K]
open GroundTheory.FunctionField.Place
variable [IsFunctionField k K]

theorem GroundTheory.FunctionField.Place.finite_ord_pos (x : K) : {v : Place k K | 0 < v.ord x}.Finite := by sorry
